import express from "express";
import crypto from "crypto";
import fs from "fs";
import { McpServer } from "@modelcontextprotocol/sdk/server/mcp.js";
import { StreamableHTTPServerTransport } from "@modelcontextprotocol/sdk/server/streamableHttp.js";
import { z } from "zod";

const app = express();
app.use(express.json({ limit: "2mb" }));

app.get("/ping", (req, res) => res.type("text/plain").send("ok"));

app.get("/", (req, res) => {
  res.send("Claude + Gemini + DeepSeek + Crypto Market MCP Server v3.3 (+ Time Machine, loss post-mortem guards) is Live!");
});

// =====================================================================
// CONFIG
// =====================================================================
const HOSTS = {
  binanceSpot: ["https://data-api", ".binance", ".vision"].join(""),
  binanceFutures: ["https://fapi", ".binance", ".com"].join(""),
  binanceApi: ["https://api", ".binance", ".com"].join(""),
  bybit: ["https://api", ".bybit", ".com"].join(""),
};

const INTERVALS = ["1m", "3m", "5m", "15m", "30m", "1h", "2h", "4h", "6h", "8h", "12h", "1d", "3d", "1w", "1M"];

const INTERVAL_MS = {
  "1m": 60e3, "3m": 180e3, "5m": 300e3, "15m": 900e3, "30m": 1800e3,
  "1h": 3600e3, "2h": 7200e3, "4h": 14400e3, "6h": 21600e3, "8h": 28800e3, "12h": 43200e3,
  "1d": 86400e3, "3d": 259200e3, "1w": 604800e3, "1M": 2678400e3,
};

const BYBIT_INTERVAL = {
  "1m": "1", "3m": "3", "5m": "5", "15m": "15", "30m": "30",
  "1h": "60", "2h": "120", "4h": "240", "6h": "360", "12h": "720",
  "1d": "D", "1w": "W", "1M": "M",
};

const STABLE_BASES = new Set([
  "USDC", "FDUSD", "TUSD", "USDP", "USDE", "USD1", "DAI", "BUSD", "EUR", "EURI", "AEUR", "GBP", "TRY", "BRL", "XUSD", "RLUSD",
]);

// =====================================================================
// TECHNICAL ANALYSIS ENGINE (pure functions, no network)
// =====================================================================
// ===== TA START =====
const lastOf = (arr) => arr[arr.length - 1];
const sig = (x, n = 6) => (x === null || x === undefined || !Number.isFinite(x) ? null : Number(x.toPrecision(n)));
const fmt = (t) => new Date(t).toISOString().slice(0, 16).replace("T", " ");
const mean = (a) => (a.length ? a.reduce((s, v) => s + v, 0) / a.length : null);
const stdev = (a) => {
  if (a.length < 2) return null;
  const m = mean(a);
  return Math.sqrt(a.reduce((s, v) => s + (v - m) ** 2, 0) / a.length);
};

function pctRank(series, value, lookback = 100) {
  const vals = series.slice(-lookback).filter((v) => v !== null && Number.isFinite(v));
  if (vals.length < 20 || value === null || value === undefined) return null;
  return Math.round((vals.filter((v) => v <= value).length / vals.length) * 100);
}

function ema(values, period) {
  const out = new Array(values.length).fill(null);
  const start = values.findIndex((v) => v !== null && v !== undefined);
  if (start < 0 || values.length - start < period) return out;
  let sum = 0;
  for (let i = start; i < start + period; i++) sum += values[i];
  let prev = sum / period;
  out[start + period - 1] = prev;
  const k = 2 / (period + 1);
  for (let i = start + period; i < values.length; i++) {
    prev = values[i] * k + prev * (1 - k);
    out[i] = prev;
  }
  return out;
}

function rsi(closes, period = 14) {
  const out = new Array(closes.length).fill(null);
  if (closes.length <= period) return out;
  let g = 0, l = 0;
  for (let i = 1; i <= period; i++) {
    const d = closes[i] - closes[i - 1];
    g += Math.max(d, 0);
    l += Math.max(-d, 0);
  }
  let ag = g / period, al = l / period;
  out[period] = al === 0 ? 100 : 100 - 100 / (1 + ag / al);
  for (let i = period + 1; i < closes.length; i++) {
    const d = closes[i] - closes[i - 1];
    ag = (ag * (period - 1) + Math.max(d, 0)) / period;
    al = (al * (period - 1) + Math.max(-d, 0)) / period;
    out[i] = al === 0 ? 100 : 100 - 100 / (1 + ag / al);
  }
  return out;
}

function trAt(cs, i) {
  if (i === 0) return cs[0].h - cs[0].l;
  return Math.max(cs[i].h - cs[i].l, Math.abs(cs[i].h - cs[i - 1].c), Math.abs(cs[i].l - cs[i - 1].c));
}

function atr(cs, period = 14) {
  const out = new Array(cs.length).fill(null);
  if (cs.length <= period) return out;
  let sum = 0;
  for (let i = 1; i <= period; i++) sum += trAt(cs, i);
  let prev = sum / period;
  out[period] = prev;
  for (let i = period + 1; i < cs.length; i++) {
    prev = (prev * (period - 1) + trAt(cs, i)) / period;
    out[i] = prev;
  }
  return out;
}

function adx(cs, period = 14) {
  const n = cs.length;
  const adxArr = new Array(n).fill(null), pdi = new Array(n).fill(null), mdi = new Array(n).fill(null);
  if (n < period * 2 + 1) return { adx: adxArr, pdi, mdi };
  const tr = [0], pdm = [0], mdm = [0];
  for (let i = 1; i < n; i++) {
    const up = cs[i].h - cs[i - 1].h;
    const down = cs[i - 1].l - cs[i].l;
    pdm.push(up > down && up > 0 ? up : 0);
    mdm.push(down > up && down > 0 ? down : 0);
    tr.push(trAt(cs, i));
  }
  let trS = 0, pS = 0, mS = 0;
  for (let i = 1; i <= period; i++) { trS += tr[i]; pS += pdm[i]; mS += mdm[i]; }
  const dx = new Array(n).fill(null);
  const calc = (i) => {
    const p = trS ? (100 * pS) / trS : 0;
    const m = trS ? (100 * mS) / trS : 0;
    pdi[i] = p; mdi[i] = m;
    dx[i] = p + m ? (100 * Math.abs(p - m)) / (p + m) : 0;
  };
  calc(period);
  for (let i = period + 1; i < n; i++) {
    trS = trS - trS / period + tr[i];
    pS = pS - pS / period + pdm[i];
    mS = mS - mS / period + mdm[i];
    calc(i);
  }
  let sum = 0;
  for (let i = period; i < 2 * period; i++) sum += dx[i];
  let prev = sum / period;
  adxArr[2 * period - 1] = prev;
  for (let i = 2 * period; i < n; i++) {
    prev = (prev * (period - 1) + dx[i]) / period;
    adxArr[i] = prev;
  }
  return { adx: adxArr, pdi, mdi };
}

function macd(closes) {
  const e12 = ema(closes, 12), e26 = ema(closes, 26);
  const line = closes.map((_, i) => (e12[i] !== null && e26[i] !== null ? e12[i] - e26[i] : null));
  const signal = ema(line, 9);
  const hist = line.map((v, i) => (v !== null && signal[i] !== null ? v - signal[i] : null));
  return { line, signal, hist };
}

function bollinger(closes, period = 20, mult = 2) {
  const n = closes.length;
  const mid = new Array(n).fill(null), up = new Array(n).fill(null), lo = new Array(n).fill(null), bw = new Array(n).fill(null);
  for (let i = period - 1; i < n; i++) {
    let s = 0;
    for (let j = i - period + 1; j <= i; j++) s += closes[j];
    const m = s / period;
    let v = 0;
    for (let j = i - period + 1; j <= i; j++) v += (closes[j] - m) ** 2;
    const sd = Math.sqrt(v / period);
    mid[i] = m; up[i] = m + mult * sd; lo[i] = m - mult * sd;
    bw[i] = m ? ((2 * mult * sd) / m) * 100 : null;
  }
  return { mid, up, lo, bw };
}

function linFit(points) {
  const n = points.length;
  let sx = 0, sy = 0, sxx = 0, sxy = 0;
  for (const p of points) { sx += p.x; sy += p.y; sxx += p.x * p.x; sxy += p.x * p.y; }
  const d = n * sxx - sx * sx;
  if (d === 0) return { slope: 0, intercept: sy / n };
  const slope = (n * sxy - sx * sy) / d;
  return { slope, intercept: (sy - slope * sx) / n };
}

// Fractal swing highs/lows. raw = every swing, alt = alternating H/L zigzag
function findSwings(cs, k = 3) {
  const raw = [];
  for (let i = k; i < cs.length - k; i++) {
    let isHigh = true, isLow = true;
    for (let j = 1; j <= k; j++) {
      if (!(cs[i].h > cs[i - j].h) || !(cs[i].h >= cs[i + j].h)) isHigh = false;
      if (!(cs[i].l < cs[i - j].l) || !(cs[i].l <= cs[i + j].l)) isLow = false;
    }
    if (isHigh) raw.push({ i, price: cs[i].h, type: "H" });
    if (isLow) raw.push({ i, price: cs[i].l, type: "L" });
  }
  raw.sort((a, b) => a.i - b.i);
  const alt = [];
  for (const s of raw) {
    const prev = lastOf(alt);
    if (prev && prev.type === s.type) {
      if ((s.type === "H" && s.price > prev.price) || (s.type === "L" && s.price < prev.price)) alt[alt.length - 1] = s;
    } else alt.push(s);
  }
  return { raw, alt };
}

function supportResistance(cs, rawSwings, A, price) {
  const n = cs.length;
  const tol = Math.max(A * 0.5, price * 0.001);
  const pts = rawSwings.map((s) => ({ price: s.price, i: s.i })).sort((a, b) => a.price - b.price);
  const clusters = [];
  for (const p of pts) {
    const c = lastOf(clusters);
    if (c && Math.abs(p.price - c.sum / c.touches) <= tol) {
      c.sum += p.price; c.touches++; c.lastI = Math.max(c.lastI, p.i);
    } else clusters.push({ sum: p.price, touches: 1, lastI: p.i });
  }
  const levels = clusters.map((c) => ({ level: c.sum / c.touches, touches: c.touches, ago: n - 1 - c.lastI }));
  const dist = (l) => Math.abs(l.level - price);
  const sup = levels.filter((l) => l.level < price).sort((a, b) => dist(a) - dist(b));
  const res = levels.filter((l) => l.level >= price).sort((a, b) => dist(a) - dist(b));
  const pick = (arr) => {
    const strong = arr.filter((l) => l.touches >= 2);
    const weak = arr.filter((l) => l.touches < 2);
    return [...strong.slice(0, 3), ...weak.slice(0, Math.max(0, 2 - strong.length))];
  };
  const shape = (l) => ({
    level: sig(l.level),
    touches: l.touches,
    strength: l.touches >= 4 ? "strong" : l.touches >= 2 ? "moderate" : "weak",
    distance_pct: sig((dist(l) / price) * 100, 3),
    distance_atr: sig(dist(l) / A, 3),
    last_touch_candles_ago: l.ago,
  });
  return {
    cluster_tolerance: sig(tol),
    supports: pick(sup).map(shape),
    resistances: pick(res).map(shape),
    period_high: sig(Math.max(...cs.map((c) => c.h))),
    period_low: sig(Math.min(...cs.map((c) => c.l))),
  };
}

function detectCandlePatterns(cs, atrArr, lookback = 5) {
  const n = cs.length;
  const out = [];
  const body = (c) => Math.abs(c.c - c.o);
  const rng = (c) => c.h - c.l;
  const up = (c) => c.h - Math.max(c.o, c.c);
  const lo = (c) => Math.min(c.o, c.c) - c.l;
  const bull = (c) => c.c > c.o;
  const bear = (c) => c.c < c.o;
  const ctxAt = (i) => {
    if (i < 6) return "none";
    const a = atrArr[i] || lastOf(atrArr);
    const mv = (cs[i - 1].c - cs[i - 6].c) / a;
    return mv > 1.5 ? "uptrend" : mv < -1.5 ? "downtrend" : "none";
  };

  for (let i = Math.max(2, n - lookback); i < n; i++) {
    const c = cs[i], p = cs[i - 1], a = cs[i - 2];
    const A = atrArr[i] || lastOf(atrArr);
    const ctx = ctxAt(i);
    const add = (pattern, bias, note) =>
      out.push({ candles_ago: n - 1 - i, time: fmt(c.t), pattern, bias, prior_trend: ctx, ...(note ? { note } : {}) });
    const r = rng(c);
    if (r <= 0) continue;
    const b = body(c);

    // ---- single candle ----
    if (b <= 0.1 * r) {
      if (lo(c) >= 0.6 * r && up(c) <= 0.1 * r) add("Dragonfly Doji", ctx === "downtrend" ? "bullish" : "neutral");
      else if (up(c) >= 0.6 * r && lo(c) <= 0.1 * r) add("Gravestone Doji", ctx === "uptrend" ? "bearish" : "neutral");
      else add(up(c) >= 0.35 * r && lo(c) >= 0.35 * r ? "Long-legged Doji" : "Doji", "neutral", "indecision");
    } else if (r >= 0.5 * A && lo(c) >= 2 * b && up(c) <= 0.25 * r) {
      if (ctx === "downtrend") add("Hammer", "bullish");
      else if (ctx === "uptrend") add("Hanging Man", "bearish");
      else add("Hammer-shaped candle", "neutral", "no clear prior trend");
    } else if (r >= 0.5 * A && up(c) >= 2 * b && lo(c) <= 0.25 * r) {
      if (ctx === "uptrend") add("Shooting Star", "bearish");
      else if (ctx === "downtrend") add("Inverted Hammer", "bullish");
      else add("Long upper-wick candle", "neutral", "rejection from highs, no clear prior trend");
    } else if (b >= 0.9 * r && r >= 0.8 * A) {
      add(bull(c) ? "Bullish Marubozu" : "Bearish Marubozu", bull(c) ? "bullish" : "bearish", "strong momentum candle");
    } else if (b <= 0.3 * r && up(c) >= 0.25 * r && lo(c) >= 0.25 * r) {
      add("Spinning Top", "neutral", "indecision");
    }

    // ---- two candle ----
    const bp = body(p);
    if (bp >= 0.3 * A && b >= 0.5 * A) {
      if (bear(p) && bull(c) && c.o <= p.c && c.c >= p.o && b > bp) add("Bullish Engulfing", "bullish");
      if (bull(p) && bear(c) && c.o >= p.c && c.c <= p.o && b > bp) add("Bearish Engulfing", "bearish");
    }
    if (bp >= 0.5 * A && b >= 0.4 * A) {
      const mid = (p.o + p.c) / 2;
      if (bear(p) && bull(c) && c.o < p.c && c.c > mid && c.c < p.o) add("Piercing Line", "bullish");
      if (bull(p) && bear(c) && c.o > p.c && c.c < mid && c.c > p.o) add("Dark Cloud Cover", "bearish");
    }
    if (bp >= 0.6 * A && b < 0.6 * bp) {
      if (bear(p) && bull(c) && c.o >= p.c && c.c <= p.o) add("Bullish Harami", "bullish");
      if (bull(p) && bear(c) && c.o <= p.c && c.c >= p.o) add("Bearish Harami", "bearish");
    }
    const tt = 0.1 * A;
    if (Math.abs(p.h - c.h) <= tt && bull(p) && bear(c) && ctx === "uptrend") add("Tweezer Top", "bearish");
    if (Math.abs(p.l - c.l) <= tt && bear(p) && bull(c) && ctx === "downtrend") add("Tweezer Bottom", "bullish");
    if (c.h < p.h && c.l > p.l) add("Inside Bar", "neutral", "compression - watch break of previous candle high/low");

    // ---- three candle ----
    const ba = body(a);
    if (bear(a) && ba >= 0.5 * A && bp <= 0.35 * ba && Math.max(p.o, p.c) <= a.c + 0.1 * A && bull(c) && c.c > (a.o + a.c) / 2)
      add("Morning Star", "bullish");
    if (bull(a) && ba >= 0.5 * A && bp <= 0.35 * ba && Math.min(p.o, p.c) >= a.c - 0.1 * A && bear(c) && c.c < (a.o + a.c) / 2)
      add("Evening Star", "bearish");
    if (
      bull(a) && bull(p) && bull(c) && p.c > a.c && c.c > p.c &&
      p.o >= a.o && p.o <= a.c && c.o >= p.o && c.o <= p.c &&
      [a, p, c].every((x) => body(x) >= 0.4 * A && up(x) <= 0.5 * body(x))
    ) add("Three White Soldiers", "bullish");
    if (
      bear(a) && bear(p) && bear(c) && p.c < a.c && c.c < p.c &&
      p.o <= a.o && p.o >= a.c && c.o <= p.o && c.o >= p.c &&
      [a, p, c].every((x) => body(x) >= 0.4 * A && lo(x) <= 0.5 * body(x))
    ) add("Three Black Crows", "bearish");
  }
  out.sort((x, y) => x.candles_ago - y.candles_ago);
  // sliding 3-candle patterns repeat on consecutive candles - keep only the most recent occurrence
  const seen = new Set();
  return out.filter((p) => {
    if (p.pattern !== "Three White Soldiers" && p.pattern !== "Three Black Crows") return true;
    if (seen.has(p.pattern)) return false;
    seen.add(p.pattern);
    return true;
  });
}

function detectChartPatterns(cs, alt, A) {
  const n = cs.length;
  const price = cs[n - 1].c;
  const out = [];
  const H = alt.filter((s) => s.type === "H");
  const L = alt.filter((s) => s.type === "L");
  const eqTol = Math.max(0.6 * A, price * 0.002);
  const maxHighSince = (i) => Math.max(...cs.slice(i).map((c) => c.h));
  const minLowSince = (i) => Math.min(...cs.slice(i).map((c) => c.l));
  const between = (a, b, type) => alt.filter((s) => s.type === type && s.i > a.i && s.i < b.i);

  // ---- Triple Top / Triple Bottom ----
  let hasTripleTop = false, hasTripleBottom = false;
  if (H.length >= 3) {
    const t3 = H.slice(-3);
    const ps = t3.map((s) => s.price);
    const m1 = between(t3[0], t3[1], "L"), m2 = between(t3[1], t3[2], "L");
    if (m1.length && m2.length && Math.max(...ps) - Math.min(...ps) <= 1.5 * eqTol && n - 1 - t3[2].i <= 50 && maxHighSince(t3[2].i) <= Math.max(...ps) + eqTol) {
      const neck = Math.min(...m1.map((s) => s.price), ...m2.map((s) => s.price));
      const top = ps.reduce((x, y) => x + y, 0) / 3;
      if (top - neck >= 1.5 * A) {
        hasTripleTop = true;
        out.push({ pattern: "Triple Top", bias: "bearish", status: price < neck ? "confirmed (neckline broken)" : "forming (neckline not broken yet)", confidence: "medium", levels: { tops: ps.map((v) => sig(v)), neckline: sig(neck), measured_target: sig(neck - (top - neck)) } });
      }
    }
  }
  if (L.length >= 3) {
    const t3 = L.slice(-3);
    const ps = t3.map((s) => s.price);
    const m1 = between(t3[0], t3[1], "H"), m2 = between(t3[1], t3[2], "H");
    if (m1.length && m2.length && Math.max(...ps) - Math.min(...ps) <= 1.5 * eqTol && n - 1 - t3[2].i <= 50 && minLowSince(t3[2].i) >= Math.min(...ps) - eqTol) {
      const neck = Math.max(...m1.map((s) => s.price), ...m2.map((s) => s.price));
      const bot = ps.reduce((x, y) => x + y, 0) / 3;
      if (neck - bot >= 1.5 * A) {
        hasTripleBottom = true;
        out.push({ pattern: "Triple Bottom", bias: "bullish", status: price > neck ? "confirmed (neckline broken)" : "forming (neckline not broken yet)", confidence: "medium", levels: { bottoms: ps.map((v) => sig(v)), neckline: sig(neck), measured_target: sig(neck + (neck - bot)) } });
      }
    }
  }

  // ---- Double Top ----
  if (!hasTripleTop && H.length >= 2) {
    const [h1, h2] = H.slice(-2);
    const mids = between(h1, h2, "L");
    if (mids.length) {
      const neck = Math.min(...mids.map((s) => s.price));
      const top = (h1.price + h2.price) / 2;
      const hi = Math.max(h1.price, h2.price);
      if (Math.abs(h1.price - h2.price) <= eqTol && top - neck >= 1.5 * A && h2.i - h1.i >= 5 && n - 1 - h2.i <= 40 && maxHighSince(h2.i) <= hi + eqTol) {
        out.push({
          pattern: "Double Top", bias: "bearish",
          status: price < neck ? "confirmed (neckline broken)" : "forming (neckline not broken yet)",
          confidence: "medium",
          levels: { top1: sig(h1.price), top2: sig(h2.price), neckline: sig(neck), measured_target: sig(neck - (top - neck)) },
        });
      }
    }
  }
  // ---- Double Bottom ----
  if (!hasTripleBottom && L.length >= 2) {
    const [l1, l2] = L.slice(-2);
    const mids = between(l1, l2, "H");
    if (mids.length) {
      const neck = Math.max(...mids.map((s) => s.price));
      const bot = (l1.price + l2.price) / 2;
      const lw = Math.min(l1.price, l2.price);
      if (Math.abs(l1.price - l2.price) <= eqTol && neck - bot >= 1.5 * A && l2.i - l1.i >= 5 && n - 1 - l2.i <= 40 && minLowSince(l2.i) >= lw - eqTol) {
        out.push({
          pattern: "Double Bottom", bias: "bullish",
          status: price > neck ? "confirmed (neckline broken)" : "forming (neckline not broken yet)",
          confidence: "medium",
          levels: { bottom1: sig(l1.price), bottom2: sig(l2.price), neckline: sig(neck), measured_target: sig(neck + (neck - bot)) },
        });
      }
    }
  }
  // ---- Head & Shoulders ----
  if (H.length >= 3) {
    const [a, b, c] = H.slice(-3);
    const m1 = between(a, b, "L"), m2 = between(b, c, "L");
    if (m1.length && m2.length) {
      const l1 = m1.reduce((x, y) => (y.price < x.price ? y : x));
      const l2 = m2.reduce((x, y) => (y.price < x.price ? y : x));
      if (
        b.price > a.price + 0.5 * A && b.price > c.price + 0.5 * A &&
        Math.abs(a.price - c.price) <= Math.max(1.0 * A, price * 0.004) &&
        n - 1 - c.i <= 50 && maxHighSince(c.i) <= b.price
      ) {
        const neckNow = l1.price + ((l2.price - l1.price) * (n - 1 - l1.i)) / (l2.i - l1.i);
        const height = b.price - (l1.price + l2.price) / 2;
        out.push({
          pattern: "Head & Shoulders", bias: "bearish",
          status: price < neckNow ? "confirmed (neckline broken)" : "forming (neckline not broken yet)",
          confidence: "medium",
          levels: { left_shoulder: sig(a.price), head: sig(b.price), right_shoulder: sig(c.price), neckline_now: sig(neckNow), measured_target: sig(neckNow - height) },
        });
      }
    }
  }
  // ---- Inverse Head & Shoulders ----
  if (L.length >= 3) {
    const [a, b, c] = L.slice(-3);
    const m1 = between(a, b, "H"), m2 = between(b, c, "H");
    if (m1.length && m2.length) {
      const h1 = m1.reduce((x, y) => (y.price > x.price ? y : x));
      const h2 = m2.reduce((x, y) => (y.price > x.price ? y : x));
      if (
        b.price < a.price - 0.5 * A && b.price < c.price - 0.5 * A &&
        Math.abs(a.price - c.price) <= Math.max(1.0 * A, price * 0.004) &&
        n - 1 - c.i <= 50 && minLowSince(c.i) >= b.price
      ) {
        const neckNow = h1.price + ((h2.price - h1.price) * (n - 1 - h1.i)) / (h2.i - h1.i);
        const height = (h1.price + h2.price) / 2 - b.price;
        out.push({
          pattern: "Inverse Head & Shoulders", bias: "bullish",
          status: price > neckNow ? "confirmed (neckline broken)" : "forming (neckline not broken yet)",
          confidence: "medium",
          levels: { left_shoulder: sig(a.price), head: sig(b.price), right_shoulder: sig(c.price), neckline_now: sig(neckNow), measured_target: sig(neckNow + height) },
        });
      }
    }
  }
  // ---- Triangles / Wedges / Channels / Range (trendline fit) ----
  const winStart = Math.max(0, n - 120);
  const hs = H.filter((s) => s.i >= winStart).slice(-4);
  const ls = L.filter((s) => s.i >= winStart).slice(-4);
  if (hs.length >= 2 && ls.length >= 2 && Math.max(lastOf(hs).i, lastOf(ls).i) >= n - 1 - 30) {
    const fitU = linFit(hs.map((s) => ({ x: s.i, y: s.price })));
    const fitL = linFit(ls.map((s) => ({ x: s.i, y: s.price })));
    const resid = (fit, pts) => Math.max(...pts.map((p) => Math.abs(p.price - (fit.slope * p.i + fit.intercept))));
    const xs = Math.min(hs[0].i, ls[0].i), xe = n - 1, span = xe - xs;
    if (resid(fitU, hs) <= 0.8 * A && resid(fitL, ls) <= 0.8 * A && span >= 15) {
      const U = (x) => fitU.slope * x + fitU.intercept;
      const Lw = (x) => fitL.slope * x + fitL.intercept;
      const gap0 = U(xs) - Lw(xs), gapE = U(xe) - Lw(xe);
      if (gap0 > 0 && gapE > 0) {
        const uN = (fitU.slope * span) / A, lN = (fitL.slope * span) / A;
        const dir = (v) => (v >= 1.5 ? "up" : v <= -1.5 ? "down" : "flat");
        const ud = dir(uN), ld = dir(lN);
        const ratio = gapE / gap0;
        const converging = ratio < 0.7;
        const parallel = ratio >= 0.8 && ratio <= 1.25;
        let name = null, bias = "neutral";
        if (converging) {
          if (ud === "flat" && ld === "up") { name = "Ascending Triangle"; bias = "bullish"; }
          else if (ud === "down" && ld === "flat") { name = "Descending Triangle"; bias = "bearish"; }
          else if (ud === "down" && ld === "up") { name = "Symmetrical Triangle"; bias = "neutral"; }
          else if (ud === "up" && ld === "up") { name = "Rising Wedge"; bias = "bearish"; }
          else if (ud === "down" && ld === "down") { name = "Falling Wedge"; bias = "bullish"; }
        } else if (parallel) {
          if (ud === "flat" && ld === "flat") name = "Rectangle / Range";
          else if (ud === "up" && ld === "up") { name = "Ascending Channel"; bias = "bullish"; }
          else if (ud === "down" && ld === "down") { name = "Descending Channel"; bias = "bearish"; }
        } else if (ratio > 1.4 && ud === "up" && ld === "down") {
          name = "Broadening Formation (expanding range)"; bias = "neutral";
        }
        if (name) {
          const upperNow = U(xe), lowerNow = Lw(xe);
          out.push({
            pattern: name, bias,
            status: price > upperNow + 0.2 * A ? "breakout above upper line" : price < lowerNow - 0.2 * A ? "breakdown below lower line" : "inside pattern",
            confidence: hs.length >= 3 && ls.length >= 3 ? "medium" : "low",
            levels: { upper_line_now: sig(upperNow), lower_line_now: sig(lowerNow), pattern_width_atr: sig((upperNow - lowerNow) / A, 3) },
            touches: { upper: hs.length, lower: ls.length },
            span_candles: span,
          });
        }
      }
    }
  }
  // ---- Bull / Bear Flag & Pennant (impulse pole + tight counter-drift consolidation) ----
  for (let fl = 6; fl <= 30; fl++) {
    const e = n - 1 - fl;
    if (e < 20) break;
    let pole = 0;
    for (let len = 3; len <= 15; len++) {
      const st = e - len;
      if (st < 0) break;
      const mv = cs[e].c - cs[st].c;
      if (Math.abs(mv) > Math.abs(pole)) pole = mv;
    }
    if (Math.abs(pole) < 4 * A) continue;
    const bull = pole > 0;
    const height = Math.abs(pole);
    const win = cs.slice(n - fl);
    const fh = Math.max(...win.map((c) => c.h)), flw = Math.min(...win.map((c) => c.l));
    const fhPrev = Math.max(...win.slice(0, -1).map((c) => c.h)), flPrev = Math.min(...win.slice(0, -1).map((c) => c.l));
    const poleTop = Math.max(...cs.slice(e - 2, e + 1).map((c) => c.h));
    const poleBot = Math.min(...cs.slice(e - 2, e + 1).map((c) => c.l));
    const retr = bull ? (cs[e].c - flw) / height : (fh - cs[e].c) / height;
    const drift = linFit(win.map((c, x) => ({ x, y: c.c }))).slope * (fl - 1);
    const ok =
      fh - flw <= 0.6 * height && retr <= 0.5 &&
      (bull ? drift <= 0.5 * A && fh <= poleTop + 0.6 * A : drift >= -0.5 * A && flw >= poleBot - 0.6 * A);
    if (!ok) continue;
    const broke = bull ? price > fhPrev + 0.2 * A : price < flPrev - 0.2 * A;
    out.push({
      pattern: bull ? "Bull Flag / Pennant" : "Bear Flag / Pennant",
      bias: bull ? "bullish" : "bearish",
      status: broke ? (bull ? "breakout above flag" : "breakdown below flag") : "forming (consolidating)",
      confidence: retr <= 0.38 ? "medium" : "low",
      levels: { pole_height: sig(height), flag_high: sig(fh), flag_low: sig(flw), retracement_pct: sig(retr * 100, 3), measured_target: sig(bull ? fh + height : flw - height) },
      flag_candles: fl,
    });
    break;
  }
  return out;
}

// ---------- extra indicators ----------
function supertrend(cs, period = 10, mult = 3) {
  const n = cs.length;
  const a = atr(cs, period);
  const line = new Array(n).fill(null), dir = new Array(n).fill(null);
  const fu = new Array(n).fill(null), fl = new Array(n).fill(null);
  for (let i = period; i < n; i++) {
    const hl2 = (cs[i].h + cs[i].l) / 2;
    const bu = hl2 + mult * a[i], bl = hl2 - mult * a[i];
    if (i === period) {
      fu[i] = bu; fl[i] = bl; dir[i] = cs[i].c >= hl2 ? 1 : -1;
    } else {
      fu[i] = bu < fu[i - 1] || cs[i - 1].c > fu[i - 1] ? bu : fu[i - 1];
      fl[i] = bl > fl[i - 1] || cs[i - 1].c < fl[i - 1] ? bl : fl[i - 1];
      if (dir[i - 1] === 1) dir[i] = cs[i].c < fl[i] ? -1 : 1;
      else dir[i] = cs[i].c > fu[i] ? 1 : -1;
    }
    line[i] = dir[i] === 1 ? fl[i] : fu[i];
  }
  return { line, dir };
}

function stochRsi(rsiArr, period = 14, kSmooth = 3, dSmooth = 3) {
  const n = rsiArr.length;
  const raw = new Array(n).fill(null);
  for (let i = period - 1; i < n; i++) {
    const w = rsiArr.slice(i - period + 1, i + 1);
    if (w.some((v) => v === null)) continue;
    const mn = Math.min(...w), mx = Math.max(...w);
    raw[i] = mx === mn ? 50 : ((rsiArr[i] - mn) / (mx - mn)) * 100;
  }
  const smaN = (arr, p) =>
    arr.map((_, i) => {
      if (i < p - 1) return null;
      const w = arr.slice(i - p + 1, i + 1);
      return w.some((v) => v === null) ? null : w.reduce((x, y) => x + y, 0) / p;
    });
  const k = smaN(raw, kSmooth);
  return { k, d: smaN(k, dSmooth) };
}

// session VWAP anchored to 00:00 UTC of the last candle's day (intraday timeframes only)
function sessionVwap(cs, intervalMs) {
  if (intervalMs >= 86400e3) return null;
  const dayStart = Math.floor(lastOf(cs).t / 86400e3) * 86400e3;
  let pv = 0, v = 0, cnt = 0;
  for (const c of cs) {
    if (c.t >= dayStart) { pv += ((c.h + c.l + c.c) / 3) * c.v; v += c.v; cnt++; }
  }
  return cnt < 3 || !v ? null : { value: pv / v, candles_in_session: cnt };
}

function volumeProfile(cs, bins = 40) {
  const hi = Math.max(...cs.map((c) => c.h)), lo = Math.min(...cs.map((c) => c.l));
  if (hi <= lo) return null;
  const step = (hi - lo) / bins;
  const vol = new Array(bins).fill(0);
  for (const c of cs) {
    const b0 = Math.min(bins - 1, Math.floor((c.l - lo) / step));
    const b1 = Math.min(bins - 1, Math.floor((c.h - lo) / step));
    const share = c.v / (b1 - b0 + 1);
    for (let b = b0; b <= b1; b++) vol[b] += share;
  }
  const total = vol.reduce((x, y) => x + y, 0);
  const poc = vol.indexOf(Math.max(...vol));
  let l = poc, h = poc, acc = vol[poc];
  while (acc < 0.7 * total && (l > 0 || h < bins - 1)) {
    const down = l > 0 ? vol[l - 1] : -1, up = h < bins - 1 ? vol[h + 1] : -1;
    if (up >= down) { h++; acc += vol[h]; } else { l--; acc += vol[l]; }
  }
  return { poc: lo + (poc + 0.5) * step, vah: lo + (h + 1) * step, val: lo + l * step };
}

// ---------- trendlines (best line through swing lows / swing highs that price respected) ----------
function findTrendline(cs, alt, type, A, price) {
  const n = cs.length;
  const pts = alt.filter((s) => s.type === type && s.i >= n - 200).slice(-8);
  const tol = 0.35 * A;
  let best = null;
  for (let a = 0; a < pts.length; a++) {
    for (let b = a + 1; b < pts.length; b++) {
      const p1 = pts[a], p2 = pts[b];
      if (p2.i - p1.i < 5) continue;
      const slope = (p2.price - p1.price) / (p2.i - p1.i);
      const val = (x) => p1.price + slope * (x - p1.i);
      let viol = 0;
      for (let k = p1.i; k < n; k++) {
        const v = val(k);
        if (type === "L" ? cs[k].c < v - tol : cs[k].c > v + tol) viol++;
      }
      if (viol > 1) continue;
      const touching = pts.filter((s) => s.i >= p1.i && Math.abs(s.price - val(s.i)) <= tol);
      if (touching.length < 2) continue;
      const lastTouch = Math.max(...touching.map((s) => s.i));
      const score = touching.length * 10 + (lastTouch / n) * 5 + ((lastTouch - p1.i) / n) * 3;
      if (!best || score > best.score) best = { score, p1, slope, val, touching, lastTouch, viol };
    }
  }
  if (!best) return null;
  const lineNow = best.val(n - 1);
  const span50 = (best.slope * 50) / A;
  const lastClose = cs[n - 1].c;
  const broken = type === "L" ? lastClose < lineNow - 0.2 * A : lastClose > lineNow + 0.2 * A;
  const recent = cs.slice(-3);
  const wickThrough = !broken && (type === "L" ? Math.min(...recent.map((c) => c.l)) < lineNow : Math.max(...recent.map((c) => c.h)) > lineNow);
  return {
    type: type === "L" ? "support line (through swing lows)" : "resistance line (through swing highs)",
    direction: span50 >= 1.5 ? "ascending" : span50 <= -1.5 ? "descending" : "flat",
    touches: best.touching.length,
    start: { time: fmt(cs[best.p1.i].t), price: sig(best.p1.price) },
    last_touch: { time: fmt(cs[best.lastTouch].t), candles_ago: n - 1 - best.lastTouch },
    line_now: sig(lineNow),
    projected_next_candle: sig(best.val(n)),
    slope_pct_per_candle: sig((best.slope / price) * 100, 3),
    price_minus_line_pct: sig(((price - lineNow) / price) * 100, 3),
    price_minus_line_atr: sig((price - lineNow) / A, 3),
    status: broken ? (type === "L" ? "BROKEN (closed below line)" : "BROKEN (closed above line)") : wickThrough ? "tested - wick through, close held" : "intact",
    closes_beyond_line: best.viol,
  };
}

// ---------- liquidity: untaken swing highs/lows, equal highs/lows, recent sweeps ----------
function liquidityAnalysis(cs, minorRaw, A, price) {
  const n = cs.length;
  const eqTol = 0.25 * A;
  const maxAfter = (i) => (i + 1 < n ? Math.max(...cs.slice(i + 1).map((c) => c.h)) : -Infinity);
  const minAfter = (i) => (i + 1 < n ? Math.min(...cs.slice(i + 1).map((c) => c.l)) : Infinity);
  const highs = minorRaw.filter((s) => s.type === "H");
  const lows = minorRaw.filter((s) => s.type === "L");
  const untakenH = highs.filter((s) => maxAfter(s.i) <= s.price && s.price > price);
  const untakenL = lows.filter((s) => minAfter(s.i) >= s.price && s.price < price);
  const cluster = (arr) => {
    const sorted = [...arr].sort((a, b) => a.price - b.price);
    const out = [];
    for (const s of sorted) {
      const c = lastOf(out);
      if (c && Math.abs(s.price - c.sum / c.n) <= eqTol) { c.sum += s.price; c.n++; c.lastI = Math.max(c.lastI, s.i); }
      else out.push({ sum: s.price, n: 1, lastI: s.i });
    }
    return out.map((c) => ({ level: c.sum / c.n, touches: c.n, ago: n - 1 - c.lastI }));
  };
  const shape = (l, side) => ({
    level: sig(l.level),
    kind: l.touches >= 2 ? `equal ${side === "buy" ? "highs" : "lows"} x${l.touches}` : `single swing ${side === "buy" ? "high" : "low"}`,
    distance_pct: sig((Math.abs(l.level - price) / price) * 100, 3),
    distance_atr: sig(Math.abs(l.level - price) / A, 3),
    age_candles: l.ago,
  });
  const nearest = (arr) => arr.sort((a, b) => Math.abs(a.level - price) - Math.abs(b.level - price)).slice(0, 4);

  const sweeps = [];
  for (let k = Math.max(4, n - 10); k < n; k++) {
    let bestH = null, bestL = null;
    for (const s of highs) {
      if (s.i > k - 3) continue;
      if (Math.max(...cs.slice(s.i + 1, k).map((c) => c.h)) > s.price) continue;
      if (cs[k].h > s.price && cs[k].c < s.price && (!bestH || s.price > bestH.price)) bestH = s;
    }
    for (const s of lows) {
      if (s.i > k - 3) continue;
      if (Math.min(...cs.slice(s.i + 1, k).map((c) => c.l)) < s.price) continue;
      if (cs[k].l < s.price && cs[k].c > s.price && (!bestL || s.price < bestL.price)) bestL = s;
    }
    if (bestH) {
      sweeps.push({
        candles_ago: n - 1 - k, time: fmt(cs[k].t), type: "buy-side liquidity sweep (bearish rejection)", level: sig(bestH.price),
        wick_beyond_atr: sig((cs[k].h - bestH.price) / A, 3), close: sig(cs[k].c),
        equal_highs_level: highs.some((s) => s !== bestH && s.i <= k - 3 && Math.abs(s.price - bestH.price) <= eqTol),
      });
    }
    if (bestL) {
      sweeps.push({
        candles_ago: n - 1 - k, time: fmt(cs[k].t), type: "sell-side liquidity sweep (bullish rejection)", level: sig(bestL.price),
        wick_beyond_atr: sig((bestL.price - cs[k].l) / A, 3), close: sig(cs[k].c),
        equal_lows_level: lows.some((s) => s !== bestL && s.i <= k - 3 && Math.abs(s.price - bestL.price) <= eqTol),
      });
    }
  }
  return {
    buy_side_pools_above: nearest(cluster(untakenH)).map((l) => shape(l, "buy")),
    sell_side_pools_below: nearest(cluster(untakenL)).map((l) => shape(l, "sell")),
    recent_sweeps_last10: sweeps.sort((a, b) => a.candles_ago - b.candles_ago),
  };
}

// ---------- market structure: BOS / CHoCH (close-based, swings confirmed with k candles delay, no look-ahead) ----------
function marketStructure(cs, majorAlt, k = 5) {
  const n = cs.length;
  const conf = majorAlt.map((s) => ({ ...s, c: s.i + k })).sort((a, b) => a.c - b.c);
  let ptr = 0, lastH = null, lastL = null, trend = null;
  const events = [];
  for (let i = 0; i < n; i++) {
    while (ptr < conf.length && conf[ptr].c <= i) {
      const s = conf[ptr++];
      if (s.type === "H") lastH = { ...s, broken: false };
      else lastL = { ...s, broken: false };
    }
    const c = cs[i].c;
    if (lastH && !lastH.broken && c > lastH.price) {
      events.push({ type: trend === "down" ? "CHoCH" : "BOS", direction: "bullish", level: lastH.price, i });
      trend = "up"; lastH.broken = true;
    } else if (lastL && !lastL.broken && c < lastL.price) {
      events.push({ type: trend === "up" ? "CHoCH" : "BOS", direction: "bearish", level: lastL.price, i });
      trend = "down"; lastL.broken = true;
    }
  }
  const label = (dir) => {
    if (trend === null) return "BOS";
    return (trend === "up" && dir === "bullish") || (trend === "down" && dir === "bearish") ? "BOS (continuation)" : "CHoCH (reversal)";
  };
  return {
    current_trend: trend === "up" ? "bullish (last break was up)" : trend === "down" ? "bearish (last break was down)" : "undefined",
    next_if_close_above: lastH && !lastH.broken ? { level: sig(lastH.price), would_be: `${label("bullish")} bullish` } : null,
    next_if_close_below: lastL && !lastL.broken ? { level: sig(lastL.price), would_be: `${label("bearish")} bearish` } : null,
    recent_events: events.slice(-5).reverse().map((e) => ({ type: e.type, direction: e.direction, broken_level: sig(e.level), time: fmt(cs[e.i].t), candles_ago: n - 1 - e.i })),
  };
}

// ---------- fair value gaps (3-candle imbalances that are not fully filled) ----------
function findFvg(cs, A, price) {
  const n = cs.length;
  const gaps = [];
  for (let k = Math.max(2, n - 100); k < n; k++) {
    const a = cs[k - 2], c = cs[k];
    const after = cs.slice(k + 1);
    if (c.l > a.h && c.l - a.h >= 0.3 * A) {
      const minLow = after.length ? Math.min(...after.map((x) => x.l)) : Infinity;
      if (minLow > a.h) gaps.push({ type: "bullish FVG", bottom: a.h, top: c.l, ago: n - 1 - k, status: minLow < c.l ? "partially filled" : "unfilled" });
    }
    if (c.h < a.l && a.l - c.h >= 0.3 * A) {
      const maxHigh = after.length ? Math.max(...after.map((x) => x.h)) : -Infinity;
      if (maxHigh < a.l) gaps.push({ type: "bearish FVG", bottom: c.h, top: a.l, ago: n - 1 - k, status: maxHigh > c.h ? "partially filled" : "unfilled" });
    }
  }
  const dist = (g) => (price >= g.bottom && price <= g.top ? 0 : Math.min(Math.abs(price - g.bottom), Math.abs(price - g.top)));
  return gaps
    .sort((x, y) => dist(x) - dist(y))
    .slice(0, 4)
    .map((g) => ({
      type: g.type, zone: [sig(g.bottom), sig(g.top)], size_atr: sig((g.top - g.bottom) / A, 3), status: g.status, candles_ago: g.ago,
      relation_to_price: price >= g.bottom && price <= g.top ? "price inside gap" : g.bottom > price ? "above price" : "below price",
    }));
}

// ---------- LIVE indicators: closed candles = history (OHLC), the still-forming candle = tick-built OHLCV ----------
// The websocket kline of the open candle is built from trades: open stays fixed, high/low/close/volume move with every tick.
// Each indicator is simply run over [closed candles + forming candle] with its own normal definition (EMA/RSI/MACD on close,
// ATR/ADX/Supertrend on high-low-close, VWAP on typical price x volume, Bollinger on close ...), which is exactly how a chart's
// real-time bar behaves. Patterns / swings / BOS-CHoCH / sweeps stay on CLOSED candles on purpose (an open candle is not a pattern yet).
function liveIndicators(all, closedN, intervalMs, now) {
  const ls = all, m = ls.length, j = m - 1, bar = ls[j];
  const closes = ls.map((c) => c.c);
  const atrA = atr(ls, 14), A = atrA[j];
  const e20 = ema(closes, 20), e50 = ema(closes, 50), e200 = ema(closes, 200);
  const rsiA = rsi(closes, 14), mc = macd(closes), ad = adx(ls, 14), bb = bollinger(closes, 20, 2);
  const stl = supertrend(ls, 10, 3), srs = stochRsi(rsiA, 14, 3, 3), vw = sessionVwap(ls, intervalMs), vp = volumeProfile(ls, 40);
  const price = bar.c;
  const elapsed = Math.max(0, Math.min(1, (now - bar.t) / intervalMs));
  const avgVol20 = mean(ls.slice(-21, -1).map((c) => c.v));
  const adxV = ad.adx[j];
  let emaAlign = "n/a";
  if (e50[j] !== null && e200[j] !== null) emaAlign = e20[j] > e50[j] && e50[j] > e200[j] ? "bullish (20>50>200)" : e20[j] < e50[j] && e50[j] < e200[j] ? "bearish (20<50<200)" : "mixed";
  return {
    note: "closed candles + the forming candle (tick-updated). Moves every tick until the candle closes; patterns/structure/sweeps are NOT part of this block.",
    bar: { open_time: fmt(bar.t), elapsed_pct: Math.round(elapsed * 100), open: sig(bar.o), high: sig(bar.h), low: sig(bar.l), close_now: sig(bar.c), volume_so_far: sig(bar.v, 4) },
    ema20: sig(e20[j]), ema50: sig(e50[j]), ema200: sig(e200[j]),
    price_vs_ema20: e20[j] === null ? null : price > e20[j] ? "above" : "below",
    price_vs_ema50: e50[j] === null ? null : price > e50[j] ? "above" : "below",
    price_vs_ema200: e200[j] === null ? null : price > e200[j] ? "above" : "below",
    ema_alignment: emaAlign,
    rsi14: sig(rsiA[j], 3),
    rsi_state: rsiA[j] === null ? null : rsiA[j] >= 70 ? "overbought" : rsiA[j] <= 30 ? "oversold" : "neutral",
    macd: { macd: sig(mc.line[j]), signal: sig(mc.signal[j]), hist: sig(mc.hist[j]), hist_sign_flipped_on_live_bar: mc.hist[j] !== null && mc.hist[j - 1] !== null ? Math.sign(mc.hist[j]) !== Math.sign(mc.hist[j - 1]) : null },
    atr14: sig(A), atr_pct: sig((A / price) * 100, 3),
    adx: { value: sig(adxV, 3), plus_di: sig(ad.pdi[j], 3), minus_di: sig(ad.mdi[j], 3) },
    bollinger: { upper: sig(bb.up[j]), mid: sig(bb.mid[j]), lower: sig(bb.lo[j]), percent_b: sig((price - bb.lo[j]) / (bb.up[j] - bb.lo[j]), 3) },
    supertrend_10_3: stl.dir[j] === null ? null : { direction: stl.dir[j] === 1 ? "up (bullish)" : "down (bearish)", line: sig(stl.line[j]), flipped_on_live_bar: stl.dir[j - 1] !== null && stl.dir[j] !== stl.dir[j - 1] },
    stoch_rsi: srs.k[j] === null ? null : { k: sig(srs.k[j], 3), d: sig(srs.d[j], 3) },
    session_vwap: vw ? { value: sig(vw.value), price_vs_vwap: price > vw.value ? "above" : "below", distance_atr: sig((price - vw.value) / A, 3) } : null,
    volume_profile: vp ? { poc: sig(vp.poc), value_area_high: sig(vp.vah), value_area_low: sig(vp.val), price_location: price > vp.vah ? "above value area" : price < vp.val ? "below value area" : "inside value area" } : null,
    rel_volume_so_far: sig(avgVol20 ? bar.v / avgVol20 : null, 3),
    rel_volume_projected: elapsed >= 0.1 && avgVol20 ? sig(bar.v / elapsed / avgVol20, 3) : null,
  };
}

// timeframe-agnostic analysis of an array of candles [{t,o,h,l,c,v}]
function analyzeCandles(all, intervalMs) {
  const now = Date.now();
  const lastRaw = lastOf(all);
  const forming = lastRaw.t + intervalMs > now;
  const cs = forming ? all.slice(0, -1) : all;
  const n = cs.length;
  if (n < 30) throw new Error(`Not enough closed candles (${n}). Need at least 30 - increase 'candles' or pick a smaller timeframe.`);

  const price = lastRaw.c;
  const i = n - 1;
  const closes = cs.map((c) => c.c);
  const vols = cs.map((c) => c.v);

  const atrArr = atr(cs, 14);
  const A = atrArr[i];
  const e20 = ema(closes, 20), e50 = ema(closes, 50), e200 = ema(closes, 200);
  const rsiArr = rsi(closes, 14);
  const mc = macd(closes);
  const ad = adx(cs, 14);
  const bb = bollinger(closes, 20, 2);

  // ---------- volatility ----------
  const atrPctSeries = atrArr.map((a, k) => (a !== null ? (a / closes[k]) * 100 : null));
  const logRet = [];
  for (let k = Math.max(1, n - 50); k < n; k++) logRet.push(Math.log(closes[k] / closes[k - 1]));
  const sdRet = stdev(logRet);
  const atrPct = (A / price) * 100;
  const atrPctile = pctRank(atrPctSeries, atrPctSeries[i], 100);
  const bwPctile = pctRank(bb.bw, bb.bw[i], 100);
  const volatility = {
    atr14: sig(A),
    atr_pct: sig(atrPct, 3),
    atr_percentile_last100: atrPctile,
    regime: atrPctile === null ? null : atrPctile >= 80 ? "high" : atrPctile <= 20 ? "low" : "normal",
    stdev_log_returns_pct_last50: sig(sdRet !== null ? sdRet * 100 : null, 3),
    avg_candle_range_pct_last20: sig(mean(cs.slice(-20).map((c) => ((c.h - c.l) / c.c) * 100)), 3),
    bollinger_bandwidth_pct: sig(bb.bw[i], 3),
    bollinger_bandwidth_percentile_last100: bwPctile,
    squeeze: bwPctile !== null && bwPctile <= 15,
    last_closed_candle_range_in_atr: sig((cs[i].h - cs[i].l) / A, 3),
    atr_distances: { x1: sig(A), x1_5: sig(A * 1.5), x2: sig(A * 2) },
  };

  // ---------- volume ----------
  const avgVol20 = mean(vols.slice(-21, -1));
  const spikes = [];
  for (let k = Math.max(20, n - 50); k < n; k++) {
    const av = mean(vols.slice(k - 20, k));
    if (av && vols[k] >= 2.5 * av) spikes.push({ time: fmt(cs[k].t), close: sig(cs[k].c), direction: cs[k].c >= cs[k].o ? "up" : "down", rel_volume: sig(vols[k] / av, 3) });
  }
  let maxRv12 = null;
  for (let k = Math.max(20, i - 11); k <= i; k++) {
    const av = mean(vols.slice(k - 20, k));
    if (av) { const rv = vols[k] / av; if (maxRv12 === null || rv > maxRv12) maxRv12 = rv; }
  }
  const volume = {
    max_rel_vol_last12: sig(maxRv12, 3),
    avg_volume_20: sig(avgVol20, 4),
    rel_volume_last: sig(avgVol20 ? vols[i] / avgVol20 : null, 3),
    avg5_vs_avg20: sig(avgVol20 ? mean(vols.slice(-5)) / avgVol20 : null, 3),
    recent_spikes_last50: spikes.slice(-3),
  };

  // ---------- swings / structure ----------
  const minor = findSwings(cs, 3);
  const major = findSwings(cs, 5);
  const Hm = major.alt.filter((s) => s.type === "H");
  const Lm = major.alt.filter((s) => s.type === "L");
  let structureLabel = "insufficient swings";
  let hh = null, hl = null;
  if (Hm.length >= 2 && Lm.length >= 2) {
    hh = Hm[Hm.length - 1].price > Hm[Hm.length - 2].price;
    hl = Lm[Lm.length - 1].price > Lm[Lm.length - 2].price;
    structureLabel = hh && hl ? "uptrend (HH + HL)" : !hh && !hl ? "downtrend (LH + LL)" : hh && !hl ? "expanding (HH + LL)" : "contracting (LH + HL)";
  }
  const lsh = lastOf(Hm), lsl = lastOf(Lm);
  const swings = {
    structure: structureLabel,
    last_swing_high: lsh ? { price: sig(lsh.price), time: fmt(cs[lsh.i].t), broken_by_price: price > lsh.price } : null,
    last_swing_low: lsl ? { price: sig(lsl.price), time: fmt(cs[lsl.i].t), broken_by_price: price < lsl.price } : null,
  };

  // ---------- fibonacci on last leg ----------
  let fib = null;
  if (major.alt.length >= 2) {
    const a = major.alt[major.alt.length - 2], b = major.alt[major.alt.length - 1];
    const hi = Math.max(a.price, b.price), lw = Math.min(a.price, b.price);
    const upLeg = b.type === "H";
    const lv = {};
    for (const r of [0.236, 0.382, 0.5, 0.618, 0.786]) lv[r] = sig(upLeg ? hi - r * (hi - lw) : lw + r * (hi - lw));
    fib = {
      last_leg: upLeg ? "up-leg (retracement levels are pullback supports)" : "down-leg (retracement levels are bounce resistances)",
      from: sig(a.price), to: sig(b.price), levels: lv,
      current_retracement_pct: sig(upLeg ? ((hi - price) / (hi - lw)) * 100 : ((price - lw) / (hi - lw)) * 100, 3),
    };
  }

  // ---------- RSI divergence ----------
  const divergence = [];
  if (Lm.length >= 2) {
    const [a, b] = Lm.slice(-2);
    if (rsiArr[a.i] !== null && rsiArr[b.i] !== null && b.price < a.price && rsiArr[b.i] > rsiArr[a.i] + 2 && n - 1 - b.i <= 40)
      divergence.push({ type: "bullish regular divergence", note: "price lower low, RSI higher low", price_lows: [sig(a.price), sig(b.price)], rsi: [sig(rsiArr[a.i], 3), sig(rsiArr[b.i], 3)] });
  }
  if (Hm.length >= 2) {
    const [a, b] = Hm.slice(-2);
    if (rsiArr[a.i] !== null && rsiArr[b.i] !== null && b.price > a.price && rsiArr[b.i] < rsiArr[a.i] - 2 && n - 1 - b.i <= 40)
      divergence.push({ type: "bearish regular divergence", note: "price higher high, RSI lower high", price_highs: [sig(a.price), sig(b.price)], rsi: [sig(rsiArr[a.i], 3), sig(rsiArr[b.i], 3)] });
  }

  // ---------- indicators ----------
  const macdCross = [];
  for (let k = Math.max(1, n - 3); k < n; k++) {
    if (mc.hist[k] !== null && mc.hist[k - 1] !== null) {
      if (mc.hist[k - 1] <= 0 && mc.hist[k] > 0) macdCross.push({ type: "bullish", candles_ago: n - 1 - k });
      if (mc.hist[k - 1] >= 0 && mc.hist[k] < 0) macdCross.push({ type: "bearish", candles_ago: n - 1 - k });
    }
  }
  const adxV = ad.adx[i];
  let emaAlign = "n/a";
  if (e50[i] !== null) {
    if (e200[i] !== null) emaAlign = e20[i] > e50[i] && e50[i] > e200[i] ? "bullish (20>50>200)" : e20[i] < e50[i] && e50[i] < e200[i] ? "bearish (20<50<200)" : "mixed";
    else emaAlign = e20[i] > e50[i] ? "bullish (20>50, 200 not available)" : "bearish (20<50, 200 not available)";
  }
  const indicators = {
    ema20: sig(e20[i]), ema50: sig(e50[i]), ema200: sig(e200[i]),
    price_vs_ema20: price > e20[i] ? "above" : "below",
    price_vs_ema50: e50[i] === null ? null : price > e50[i] ? "above" : "below",
    price_vs_ema200: e200[i] === null ? null : price > e200[i] ? "above" : "below",
    ema_alignment: emaAlign,
    ema20_slope_atr_10: e20[i - 10] !== null ? sig((e20[i] - e20[i - 10]) / A, 3) : null,
    rsi14: sig(rsiArr[i], 3),
    rsi_state: rsiArr[i] >= 70 ? "overbought" : rsiArr[i] <= 30 ? "oversold" : "neutral",
    macd: { macd: sig(mc.line[i]), signal: sig(mc.signal[i]), hist: sig(mc.hist[i]), recent_cross: macdCross },
    adx: { value: sig(adxV, 3), plus_di: sig(ad.pdi[i], 3), minus_di: sig(ad.mdi[i], 3), strength: adxV === null ? null : adxV < 20 ? "no/weak trend" : adxV < 25 ? "developing" : adxV < 40 ? "strong trend" : "very strong trend" },
    bollinger: { upper: sig(bb.up[i]), mid: sig(bb.mid[i]), lower: sig(bb.lo[i]), percent_b: sig((price - bb.lo[i]) / (bb.up[i] - bb.lo[i]), 3) },
  };

  // ---------- sideways detector ----------
  const W = Math.min(40, n - 1);
  const winC = cs.slice(n - W);
  const rangeHi = Math.max(...winC.map((c) => c.h)), rangeLo = Math.min(...winC.map((c) => c.l));
  const rangeW = rangeHi - rangeLo;
  let path = 0;
  for (let k = n - W; k < n; k++) path += Math.abs(closes[k] - closes[k - 1]);
  const er = path ? Math.abs(closes[i] - closes[i - W]) / path : 0;
  const fitW = linFit(closes.slice(n - W).map((y, x) => ({ x, y })));
  const driftRatio = rangeW ? (Math.abs(fitW.slope) * (W - 1)) / rangeW : 0;
  let crosses = 0;
  for (let k = n - W + 1; k < n; k++) {
    if (e20[k] !== null && e20[k - 1] !== null && Math.sign(closes[k] - e20[k]) !== Math.sign(closes[k - 1] - e20[k - 1])) crosses++;
  }
  // transitions between top-25% and bottom-25% zones of the range (a range swings both ways, a trend goes one way)
  let transitions = 0, zone = null;
  for (let k = n - W; k < n; k++) {
    const z = closes[k] >= rangeLo + 0.75 * rangeW ? "top" : closes[k] <= rangeLo + 0.25 * rangeW ? "bottom" : null;
    if (z) { if (zone && z !== zone) transitions++; zone = z; }
  }
  // is the recent action contained inside the earlier range (no breakout in progress)?
  const older = cs.slice(n - W, n - 10), recent = cs.slice(n - 10);
  const contained =
    Math.max(...recent.map((c) => c.h)) <= Math.max(...older.map((c) => c.h)) + 0.5 * A &&
    Math.min(...recent.map((c) => c.l)) >= Math.min(...older.map((c) => c.l)) - 0.5 * A;
  const rangeAtr = rangeW / A;
  const checks = [
    { check: "ADX below 20 (no trend strength)", value: sig(adxV, 3), passed: adxV !== null ? adxV < 20 : null },
    { check: `Efficiency ratio below 0.30 over ${W} candles (price going nowhere)`, value: sig(er, 3), passed: er < 0.3 },
    { check: "Regression drift below 35% of range height (no net direction)", value: sig(driftRatio, 3), passed: driftRatio < 0.35 },
    { check: `Price crossed EMA20 at least 3 times in ${W} candles`, value: crosses, passed: crosses >= 3 },
    { check: "Price swung between range top and bottom at least twice", value: transitions, passed: transitions >= 2 },
    { check: "Last 10 candles stay inside the earlier range (no breakout in progress)", value: contained, passed: contained },
  ];
  const valid = checks.filter((c) => c.passed !== null);
  const score = valid.filter((c) => c.passed).length;
  const ratio = valid.length ? score / valid.length : 0;

  let bs = 0;
  bs += price > e20[i] ? 1 : -1;
  if (e50[i] !== null) bs += e20[i] > e50[i] ? 1 : -1;
  if (mc.hist[i] !== null) bs += mc.hist[i] > 0 ? 1 : -1;
  if (ad.pdi[i] !== null) bs += ad.pdi[i] > ad.mdi[i] ? 1 : -1;
  bs += rsiArr[i] > 50 ? 1 : -1;
  if (hh !== null && hl !== null) { if (hh && hl) bs += 1; else if (!hh && !hl) bs -= 1; }
  const bias = bs >= 3 ? "bullish" : bs <= -3 ? "bearish" : "neutral";

  const verdict = ratio >= 0.8 ? "SIDEWAYS (strong)" : ratio >= 0.6 ? "SIDEWAYS (likely)" : ratio >= 0.4 ? "TRANSITION / mixed" : `TRENDING (${bias})`;
  const sideways = {
    verdict,
    score: `${score}/${valid.length}`,
    checks,
    range: {
      window_candles: W, high: sig(rangeHi), low: sig(rangeLo), mid: sig((rangeHi + rangeLo) / 2),
      width_pct: sig(((rangeHi - rangeLo) / price) * 100, 3), width_atr: sig(rangeAtr, 3),
      price_position_in_range_pct: sig(((price - rangeLo) / (rangeHi - rangeLo)) * 100, 3),
    },
  };

  // ---------- S/R, patterns ----------
  const support_resistance = supportResistance(cs, minor.raw, A, price);
  const candlestick_patterns = detectCandlePatterns(cs, atrArr, 5);
  const chart_patterns = detectChartPatterns(cs, major.alt, A);

  // ---------- trendlines, liquidity, structure (BOS/CHoCH), FVG ----------
  const trendlines = {
    support: findTrendline(cs, major.alt, "L", A, price),
    resistance: findTrendline(cs, major.alt, "H", A, price),
  };
  const liquidity = liquidityAnalysis(cs, minor.raw, A, price);
  const market_structure = marketStructure(cs, major.alt, 5);
  const fair_value_gaps = findFvg(cs, A, price);

  // ---------- extra indicators: Supertrend, StochRSI, VWAP, volume profile ----------
  const stl = supertrend(cs, 10, 3);
  let flipAgo = 0;
  while (i - flipAgo - 1 >= 0 && stl.dir[i - flipAgo - 1] === stl.dir[i]) flipAgo++;
  const srs = stochRsi(rsiArr, 14, 3, 3);
  const vw = sessionVwap(cs, intervalMs);
  const vp = volumeProfile(cs, 40);
  const extra_indicators = {
    supertrend_10_3: stl.dir[i] === null ? null : {
      direction: stl.dir[i] === 1 ? "up (bullish)" : "down (bearish)", line: sig(stl.line[i]),
      distance_atr: sig(Math.abs(price - stl.line[i]) / A, 3), candles_since_flip: flipAgo < i - 10 ? `${flipAgo}+` : flipAgo,
    },
    stoch_rsi: srs.k[i] === null ? null : {
      k: sig(srs.k[i], 3), d: sig(srs.d[i], 3),
      state: srs.k[i] >= 80 ? "overbought" : srs.k[i] <= 20 ? "oversold" : "neutral",
      cross: srs.d[i] === null || srs.d[i - 1] === null || srs.k[i - 1] === null ? null : srs.k[i - 1] <= srs.d[i - 1] && srs.k[i] > srs.d[i] ? "bullish K crossed above D" : srs.k[i - 1] >= srs.d[i - 1] && srs.k[i] < srs.d[i] ? "bearish K crossed below D" : "none",
    },
    session_vwap: vw ? { value: sig(vw.value), price_vs_vwap: price > vw.value ? "above" : "below", distance_atr: sig((price - vw.value) / A, 3), candles_in_session: vw.candles_in_session } : null,
    volume_profile: vp ? {
      poc: sig(vp.poc), value_area_high: sig(vp.vah), value_area_low: sig(vp.val),
      price_location: price > vp.vah ? "above value area" : price < vp.val ? "below value area" : "inside value area",
      covers_candles: n,
    } : null,
  };

  // ---------- recent range / shock stats (used by the stop-hunt guard in scoreDirection) ----------
  const trSeries = cs.map((_, k) => trAt(cs, k));
  const trSorted = trSeries.slice(-100).sort((x, y) => x - y);
  const trMedian = trSorted.length ? (trSorted.length % 2 ? trSorted[(trSorted.length - 1) / 2] : (trSorted[trSorted.length / 2 - 1] + trSorted[trSorted.length / 2]) / 2) : null;
  const w12 = cs.slice(-12), w24 = cs.slice(-24);
  const recent_range = {
    low12: sig(Math.min(...w12.map((c) => c.l))), high12: sig(Math.max(...w12.map((c) => c.h))),
    low24: sig(Math.min(...w24.map((c) => c.l))), high24: sig(Math.max(...w24.map((c) => c.h))),
    mean_tr20: sig(mean(trSeries.slice(-20))),
    max_tr12_vs_median: trMedian ? sig(Math.max(...trSeries.slice(-12)) / trMedian, 3) : null,
  };

  const candlesAgo = (t) => Math.round((now - t) / intervalMs);
  return {
    meta: {
      candles_total: all.length,
      candles_analyzed_closed: n,
      first_candle: fmt(cs[0].t),
      last_closed_candle: fmt(cs[i].t),
      last_closed_ohlc: { o: sig(cs[i].o), h: sig(cs[i].h), l: sig(cs[i].l), c: sig(cs[i].c), v: sig(cs[i].v, 4) },
      timezone: "UTC (IST = UTC+5:30)",
      current_price: sig(price),
      forming_candle: forming
        ? {
            open_time: fmt(lastRaw.t), open: sig(lastRaw.o), high: sig(lastRaw.h), low: sig(lastRaw.l), now: sig(lastRaw.c),
            volume_so_far: sig(lastRaw.v, 4),
            elapsed_pct: Math.min(100, Math.round(((now - lastRaw.t) / intervalMs) * 100)),
            note: "excluded from the closed-candle indicators/patterns above; see live_indicators for tick-updated values",
          }
        : null,
      data_age_candles: forming ? 0 : candlesAgo(lastRaw.t) - 1,
    },
    trend: { bias, bias_score: `${bs} (range -6..+6)`, structure: swings.structure, ema_alignment: emaAlign },
    sideways,
    volatility,
    recent_range,
    volume,
    indicators,
    support_resistance,
    swings,
    fibonacci: fib,
    divergence,
    candlestick_patterns,
    chart_patterns,
    trendlines,
    liquidity,
    market_structure,
    fair_value_gaps,
    extra_indicators,
    live_indicators: forming && all.length >= 60 ? liveIndicators(all, n, intervalMs, now) : null,
  };
}

function briefOf(a) {
  return {
    verdict: a.sideways.verdict,
    bias: a.trend.bias,
    structure: a.trend.structure,
    adx: a.indicators.adx.value,
    rsi14: a.indicators.rsi14,
    atr_pct: a.volatility.atr_pct,
    volatility_regime: a.volatility.regime,
    rel_volume_last: a.volume.rel_volume_last,
    nearest_support: a.support_resistance.supports[0]?.level ?? null,
    nearest_resistance: a.support_resistance.resistances[0]?.level ?? null,
    candle_patterns_last2: a.candlestick_patterns.filter((p) => p.candles_ago <= 1).map((p) => `${p.pattern} (${p.bias})`),
    chart_patterns: a.chart_patterns.map((p) => `${p.pattern} [${p.status}]`),
    last_structure_event: a.market_structure.recent_events[0] ? `${a.market_structure.recent_events[0].type} ${a.market_structure.recent_events[0].direction} (${a.market_structure.recent_events[0].candles_ago} candles ago)` : null,
    supertrend: a.extra_indicators.supertrend_10_3?.direction ?? null,
    trendline_status: { support: a.trendlines.support?.status ?? null, resistance: a.trendlines.resistance?.status ?? null },
    recent_liquidity_sweep: a.liquidity.recent_sweeps_last10[0]?.type ?? null,
  };
}

// ---------- PRECAUTIONS (hard filters + position sizing) ----------
const nthSundayUtc = (y, m, n) => {
  const first = (7 - new Date(Date.UTC(y, m, 1)).getUTCDay()) % 7;
  return 1 + first + (n - 1) * 7;
};
function usCashOpenUtcMin(d) {
  const y = d.getUTCFullYear();
  const dstStart = Date.UTC(y, 2, nthSundayUtc(y, 2, 2), 7); // 2nd Sunday of March
  const dstEnd = Date.UTC(y, 10, nthSundayUtc(y, 10, 1), 6); // 1st Sunday of November
  const dst = d.getTime() >= dstStart && d.getTime() < dstEnd;
  return dst ? 13 * 60 + 30 : 14 * 60 + 30; // 09:30 New York in UTC
}
function inUsOpenWindow(d, guardMin) {
  const dow = d.getUTCDay();
  if (dow === 0 || dow === 6) return false;
  const m = d.getUTCHours() * 60 + d.getUTCMinutes();
  const open = usCashOpenUtcMin(d);
  return m >= open - guardMin && m <= open + guardMin;
}
const isStockPerp = (symbol, list) => {
  const base = String(symbol || "").toUpperCase().replace(/(USDT|USDC|FDUSD|BUSD)$/, "");
  return (list || []).includes(base);
};

// Returns a string (why the trade is blocked) or null. Mirrors the lessons from the POWER stop-out:
// no entry without a confirming closed candle, never inside a squeeze / dead volume / spike candle, never chase.
function precautionCheck(a, dir, cfg, f) {
  const L = dir === "long";
  const A = a.volatility.atr14;
  const price = a.meta.current_price;
  const lc = a.meta.last_closed_ohlc;
  const relVol = a.volume.rel_volume_last;

  if (cfg.symbol && isStockPerp(cfg.symbol, cfg.stockPerps) && inUsOpenWindow(new Date(), cfg.usOpenGuardMin)) {
    return `US stock-market open window (+/-${cfg.usOpenGuardMin} min) on a stock perp - wait for the open volatility to settle`;
  }
  // --- stop-hunt guard: regimes where a 5m stop cannot survive the wicks ---
  const pctile = a.volatility.atr_percentile_last100;
  if (cfg.noTradePctile > 0 && pctile !== null && pctile !== undefined && pctile >= cfg.noTradePctile) {
    return `ATR percentile ${pctile} >= ${cfg.noTradePctile}: blow-off / stop-hunt regime, wicks are larger than any sane 5m stop`;
  }
  const shockX = a.recent_range?.max_tr12_vs_median;
  if (cfg.shockTrMult > 0 && shockX !== null && shockX !== undefined && shockX > cfg.shockTrMult) {
    return `shock candle in the last 12 candles (${shockX}x median range) - wait for volatility to settle`;
  }
  const vwx = a.extra_indicators?.session_vwap;
  const vwDist = vwx && Number.isFinite(vwx.distance_atr) ? (L ? 1 : -1) * vwx.distance_atr : null; // ATR distance on the trade side of VWAP
  const rsiNow = a.indicators.rsi14;
  if (vwDist !== null && rsiNow !== null && (L ? rsiNow > cfg.extRsi : rsiNow < 100 - cfg.extRsi) && vwDist > cfg.extVwapAtr) {
    return `parabolic: RSI ${rsiNow} and ${vwDist.toFixed(1)} ATR from VWAP - do not enter`;
  }
  if (cfg.extendedVwapAtr > 0 && vwDist !== null && vwDist > cfg.extendedVwapAtr) {
    return `extended: ${vwDist.toFixed(1)} ATR from VWAP - wait for a pullback toward VWAP/EMA20`;
  }
  if (relVol !== null && relVol !== undefined && relVol < cfg.minRelVol) {
    return `dead volume (${relVol}x avg, below ${cfg.minRelVol}x)`;
  }
  if (a.volatility.squeeze && !(relVol !== null && relVol >= 1.2 && (f.freshBos || f.freshChoch))) {
    return "Bollinger squeeze - direction not decided yet; wait for a breakout candle with volume (>=1.2x)";
  }
  const rangeAtr = a.volatility.last_closed_candle_range_in_atr;
  if (rangeAtr !== null && rangeAtr !== undefined && rangeAtr >= cfg.spikeAtr) {
    return `spike candle just printed (${rangeAtr} ATR range) - wait 2-3 candles or a retest`;
  }
  if (lc && (L ? lc.c <= lc.o : lc.c >= lc.o)) {
    return `no confirmation: last closed candle is not ${L ? "green" : "red"} - wait for a ${L ? "green" : "red"} close in the trade direction`;
  }
  if (lc && A && (L ? price - lc.c : lc.c - price) > cfg.maxChaseAtr * A) {
    return `price already ran >${cfg.maxChaseAtr} ATR past the confirmation close - do not chase, wait for a pullback`;
  }

  // --- post-mortem precautions (TRUMP / LTC / TRX review) ---
  const oppBias = L ? "bearish" : "bullish";
  // P6: do not chase an overbought / oversold move
  if (cfg.maxRsi > 0 && rsiNow !== null && rsiNow !== undefined && (L ? rsiNow > cfg.maxRsi : rsiNow < 100 - cfg.maxRsi)) {
    return `RSI ${rsiNow} beyond ${L ? cfg.maxRsi : 100 - cfg.maxRsi} - overextended, do not chase`;
  }
  // P3: bearish (for longs) warnings in the last 3 candles
  if (cfg.blockOppWarnings) {
    const strongOpp = (a.candlestick_patterns || []).find((p) => p.bias === oppBias && p.candles_ago <= 2 && /engulfing|evening star|morning star|marubozu|shooting star|three (black|white)|dark cloud|piercing/i.test(p.pattern));
    if (strongOpp) return `opposite candle pattern: ${strongOpp.pattern} (${strongOpp.candles_ago} candle(s) ago) - wait for confirmation`;
    const oppSweep = ((a.liquidity && a.liquidity.recent_sweeps_last10) || []).find((x) => x.candles_ago <= 3 && String(x.type).includes(L ? "buy-side" : "sell-side"));
    if (oppSweep) return `opposite liquidity sweep ${oppSweep.candles_ago} candle(s) ago (${oppSweep.type} @${oppSweep.level}) - rejection risk`;
    const oppDiv = (a.divergence || []).find((d) => String(d.type).startsWith(oppBias));
    if (oppDiv) return `${oppDiv.type} on RSI - momentum fading against the trade`;
  }
  // P2: bias lost - too many conditions on the wrong side
  const ind2 = a.indicators;
  const conflicts = [];
  if (ind2.price_vs_ema20 === (L ? "below" : "above")) conflicts.push(`price ${L ? "below" : "above"} EMA20`);
  const vw2 = a.extra_indicators && a.extra_indicators.session_vwap;
  if (vw2 && vw2.price_vs_vwap === (L ? "below" : "above")) conflicts.push(`price ${L ? "below" : "above"} session VWAP`);
  const di2 = ind2.adx;
  if (di2 && di2.plus_di !== null && di2.minus_di !== null && (L ? di2.plus_di - di2.minus_di : di2.minus_di - di2.plus_di) < cfg.minDiGap) conflicts.push(`DI gap < ${cfg.minDiGap} in trade direction`);
  const mx2 = ((ind2.macd && ind2.macd.recent_cross) || []).find((c) => c.type === oppBias);
  if (mx2) conflicts.push(`${oppBias} MACD cross ${mx2.candles_ago} candle(s) ago`);
  if (cfg.maxBiasConflicts > 0 && conflicts.length >= cfg.maxBiasConflicts) {
    return `bias lost (${conflicts.join("; ")})`;
  }

  // --- loss post-mortem precautions (1000PEPE long / EDEN short, 2026-12-17) ---
  // P9: counter-trend "pullback": price on the wrong side of BOTH EMA20 and EMA50 and no fresh CHoCH in our direction
  //     (that is a bear/bull flag against us, not a pullback inside a trend)
  if (cfg.emaAlignBlock && ind2.price_vs_ema20 === (L ? "below" : "above") && ind2.price_vs_ema50 === (L ? "below" : "above") && !f.freshChoch) {
    return `counter-trend: price ${L ? "below" : "above"} BOTH EMA20 and EMA50 with no fresh ${L ? "bullish" : "bearish"} CHoCH - a flag against the trade, not a pullback`;
  }
  // P10: strong sideways regime and price is not at the range edge -> only range-edge fades are allowed
  if (cfg.blockSidewaysMid && String(a.sideways.verdict).startsWith("SIDEWAYS (strong)")) {
    const posR = a.sideways.range.price_position_in_range_pct;
    if (posR !== null && posR !== undefined && !(L ? posR <= 25 : posR >= 75)) {
      return `strong sideways regime (${a.sideways.score}) and price is ${posR}% of the range - only range-edge fades are allowed, no mid-range entries`;
    }
  }
  // P11: post-spike fade: a >=3x volume candle in the last 12 candles and volume is now below average -> wait for a volume-backed re-test
  const rv12 = a.volume.max_rel_vol_last12;
  if (cfg.spikeCooldownRelVol > 0 && rv12 !== null && rv12 !== undefined && rv12 >= cfg.spikeCooldownRelVol && relVol !== null && relVol !== undefined && relVol < 1) {
    return `post-spike fade: a ${rv12}x volume candle printed within the last 12 candles and volume is now only ${relVol}x - wait for the re-test to expand on volume`;
  }
  return null;
}

// Stop placement guard (EDEN short / 1000PEPE long post-mortem): both stops sat ON a multi-touch S/R level and were swept by one wick.
// Returns a string (why the stop is badly placed) or null. The stop must be >= poolBufAtr x ATR BEYOND every cluster (>= poolMinTouches touches)
// on the entry side of it - never on the level and never just inside it.
function slClusterCheck(a, dir, entry, sl, cfg) {
  const L = dir === "long";
  const A = a && a.volatility && a.volatility.atr14;
  if (!(A > 0) || !(sl > 0)) return null;
  const buf = (cfg.poolBufAtr ?? 0.75) * A;
  const minT = cfg.poolMinTouches ?? 3;
  const levels = (L ? a.support_resistance.supports : a.support_resistance.resistances) || [];
  for (const p of levels) {
    if (!(p.touches >= minT)) continue;
    if (L ? !(p.level < entry) : !(p.level > entry)) continue; // cluster must lie on the stop side of the entry
    const gap = L ? p.level - sl : sl - p.level; // > 0: stop is beyond the level by this much
    if (gap < buf && gap > -0.5 * A) {
      const safe = L ? p.level - buf : p.level + buf;
      return `stop ${sig(sl)} sits ${gap >= 0 ? "just behind" : "right in front of"} a ${p.touches}-touch ${L ? "support" : "resistance"} cluster @${p.level} - it needs >= ${cfg.poolBufAtr ?? 0.75} ATR beyond it (stop ${L ? "<=" : ">="} ${sig(safe)}); then cut the size to keep 2% risk`;
    }
  }
  return null;
}

// 2% risk sizing (+ half size when confidence is low) and a leverage that keeps liquidation >= 3x the stop distance away.
function positionPlan(riskPctOfPrice, lowConfidence, cfg) {
  const sizeFactor = lowConfidence ? 0.5 : 1;
  const accountRisk = cfg.riskPct * sizeFactor;
  let notional = accountRisk / riskPctOfPrice; // x account equity
  const spot = cfg.market !== "futures";
  let note = lowConfidence ? "LOW CONFIDENCE: half size" : "full size";
  if (spot && notional > 1) {
    notional = 1;
    note += " (spot: capped at 1x account, real risk is lower than target)";
  }
  const out = {
    account_risk_pct: sig(spot ? Math.min(accountRisk, notional * riskPctOfPrice) : accountRisk, 3),
    size_factor: sizeFactor,
    notional_x_account: sig(notional, 3),
    note,
  };
  if (spot) return { ok: true, plan: { ...out, leverage: "spot (no leverage)" } };
  const minLev = Math.max(1, Math.ceil(notional));
  const maxSafeLev = Math.max(1, Math.floor(100 / (3 * riskPctOfPrice)));
  const hardCap = Math.min(cfg.maxLeverage, maxSafeLev);
  if (minLev > hardCap) return { ok: false, why: `stop too tight: needs ${minLev}x leverage, safe cap is ${hardCap}x` };
  const suggested = Math.min(hardCap, Math.max(minLev, 2, Math.ceil(notional * 1.5)));
  return { ok: true, plan: { ...out, suggested_leverage: suggested, margin_mode: "isolated", margin_pct_of_account: sig((notional / suggested) * 100, 3) } };
}

// ---------- trade setup rules (pure function of the analysis object) ----------
function scoreDirection(a, dir, cfg) {
  const L = dir === "long";
  const sgn = L ? 1 : -1;
  const wantBias = L ? "bullish" : "bearish";
  const oppBias = L ? "bearish" : "bullish";
  const price = a.meta.current_price;
  const A = a.volatility.atr14;
  const reasons = [], warnings = [];
  let score = 0;
  const add = (pts, text) => { score += pts; reasons.push(`+${pts} ${text}`); };
  const sub = (pts, text) => { score -= pts; warnings.push(`-${pts} ${text}`); };
  const ms = a.market_structure || {};
  const ind = a.indicators;
  const ex = a.extra_indicators || {};
  const ct = String(ms.current_trend || "");
  const msTrend = ct.startsWith("bullish") ? 1 : ct.startsWith("bearish") ? -1 : 0;
  const ev0 = ms.recent_events && ms.recent_events[0];
  const freshChoch = !!(ev0 && ev0.type === "CHoCH" && ev0.direction === wantBias && ev0.candles_ago <= 3);
  const freshBos = !!(ev0 && ev0.type === "BOS" && ev0.direction === wantBias && ev0.candles_ago <= 2);
  let trigger = false;

  // --- structure ---
  if (freshChoch) { add(3, `fresh ${wantBias} CHoCH (${ev0.candles_ago} candles ago)`); trigger = true; }
  else if (msTrend === sgn) add(2, `market structure ${wantBias}`);
  else if (msTrend === -sgn) sub(2, "against market structure (no CHoCH yet)");
  if (freshBos) { add(1, `fresh ${wantBias} BOS (${ev0.candles_ago} candles ago)`); trigger = true; }

  // --- trend / momentum ---
  if (a.trend.bias === wantBias) add(1, `trend bias ${wantBias}`);
  const e20 = ind.price_vs_ema20, e50 = ind.price_vs_ema50;
  const emaWant = L ? "above" : "below";
  if (e20 === emaWant && (e50 === null || e50 === emaWant)) add(1, `price ${emaWant} EMA20/50`);
  if (String(ex.supertrend_10_3?.direction || "").startsWith(L ? "up" : "down")) add(1, "Supertrend agrees");
  if (ind.macd.hist !== null && (L ? ind.macd.hist > 0 : ind.macd.hist < 0)) add(1, "MACD histogram agrees");
  if (ind.adx.value !== null && ind.adx.value >= 20 && (L ? ind.adx.plus_di > ind.adx.minus_di : ind.adx.minus_di > ind.adx.plus_di)) add(1, `ADX ${ind.adx.value} with DI agreeing`);
  if (ex.session_vwap && ex.session_vwap.price_vs_vwap === emaWant) add(1, `price ${emaWant} session VWAP`);

  // --- trigger candle ---
  const recentC = (a.candlestick_patterns || []).filter((p) => p.candles_ago <= 1);
  const goodC = recentC.filter((p) => p.bias === wantBias);
  const badC = recentC.filter((p) => p.bias === oppBias);
  if (goodC.length) { add(2, `candle: ${goodC.map((p) => p.pattern).join(", ")}`); trigger = true; }
  else if (badC.length) sub(1, `opposite candle: ${badC.map((p) => p.pattern).join(", ")}`);

  // --- liquidity sweep ---
  const sweeps = (a.liquidity && a.liquidity.recent_sweeps_last10) || [];
  const goodSw = sweeps.find((x) => x.candles_ago <= 5 && x.type.includes(L ? "sell-side" : "buy-side"));
  const badSw = sweeps.find((x) => x.candles_ago <= 3 && x.type.includes(L ? "buy-side" : "sell-side"));
  if (goodSw) { add(2, `${L ? "sell-side" : "buy-side"} liquidity sweep + reclaim @${goodSw.level} (${goodSw.candles_ago} candles ago)`); trigger = true; }
  if (badSw) sub(2, `opposite liquidity sweep @${badSw.level}`);

  // --- volume ---
  if (a.volume.rel_volume_last !== null && a.volume.rel_volume_last >= 1.2) add(1, `volume ${a.volume.rel_volume_last}x average`);

  // --- chart patterns (score only, never a trigger) ---
  const cp = a.chart_patterns || [];
  const failed = (p) => /FAILED/i.test(p.status);
  const isBreak = (p) => /confirmed|breakout|breakdown/i.test(p.status) && !failed(p);
  const goodP = cp.filter((p) => p.bias === wantBias && !failed(p));
  const strongP = goodP.find(isBreak);
  if (strongP) add(2, `${strongP.pattern} (${strongP.status})`);
  else if (goodP[0]) add(1, `${goodP[0].pattern} (${goodP[0].status})`);
  const badP = cp.find((p) => p.bias === oppBias && isBreak(p));
  if (badP) sub(2, `opposite pattern: ${badP.pattern} (${badP.status})`);

  // --- levels / lines / gaps ---
  const sr = (L ? a.support_resistance.supports : a.support_resistance.resistances) || [];
  if (sr[0] && sr[0].distance_atr <= 1.0 && sr[0].strength !== "weak") add(1, `at ${L ? "support" : "resistance"} ${sr[0].level} (${sr[0].strength})`);
  const tl = a.trendlines && (L ? a.trendlines.support : a.trendlines.resistance);
  if (tl && /intact/i.test(tl.status) && Math.abs(tl.price_minus_line_atr) <= 1.0) add(1, `respecting ${tl.direction} trendline @${tl.line_now}`);
  const fvgHit = (a.fair_value_gaps || []).find((g) => g.type.startsWith(L ? "bullish" : "bearish") && g.relation_to_price === "price inside gap");
  if (fvgHit) add(1, `reacting inside ${fvgHit.type}`);

  // --- RSI exhaustion ---
  const rsiV = ind.rsi14;
  if (rsiV !== null && (L ? rsiV >= 75 : rsiV <= 25)) sub(2, `RSI ${rsiV} already extreme`);

  // --- regime ---
  const sideways = String(a.sideways.verdict).startsWith("SIDEWAYS");
  const pos = a.sideways.range.price_position_in_range_pct;
  if (sideways) {
    if (L ? pos <= 25 : pos >= 75) add(2, `range ${L ? "bottom" : "top"} fade (${pos}% of range)`);
    else if (L ? pos >= 75 : pos <= 25) sub(2, `${L ? "buying range top" : "selling range bottom"} (${pos}% of range)`);
    else if (pos > 40 && pos < 60) sub(1, "mid-range, no edge");
  } else if (ind.ema20 && msTrend === sgn && Math.abs((price - ind.ema20) / A) <= 1.0) add(1, "pullback to EMA20 inside trend");

  const base = { direction: dir, score, reasons, warnings };
  if (!trigger) return { ...base, pass: false, rejected: "no trigger (needs fresh CHoCH/BOS, reversal candle or liquidity sweep)" };

  // --- precautions: hard filters ---
  const blockedBy = precautionCheck(a, dir, cfg, { freshBos, freshChoch });
  if (blockedBy) return { ...base, pass: false, rejected: `PRECAUTION: ${blockedBy}` };

  // --- trade plan: stop-hunt aware stop (soft close-stop + hard stop), level-based targets ---
  const sweepExtreme = goodSw ? (L ? goodSw.level - (goodSw.wick_beyond_atr || 0) * A : goodSw.level + (goodSw.wick_beyond_atr || 0) * A) : null;
  const rr_ = a.recent_range;
  const pctile = a.volatility.atr_percentile_last100;
  const sA = Math.max(A, (rr_ && rr_.mean_tr20) || 0); // stressed ATR
  const bufMult = pctile === null || pctile === undefined || pctile < 50 ? cfg.slBuf[0] : pctile < 80 ? cfg.slBuf[1] : cfg.slBuf[2];
  const extreme = rr_ ? (L ? Math.min(rr_.low12, rr_.low24) : Math.max(rr_.high12, rr_.high24)) : (L ? price - 1.5 * A : price + 1.5 * A);
  let soft = L ? extreme - bufMult * sA : extreme + bufMult * sA;
  // liquidity pools: levels with >=poolMinTouches touches within 4 ATR behind price -> the stop must sit beyond them
  for (const p of (L ? a.support_resistance.supports : a.support_resistance.resistances) || []) {
    const d = L ? price - p.level : p.level - price;
    if (p.touches >= cfg.poolMinTouches && d > 0 && d <= 4 * A) soft = L ? Math.min(soft, p.level - cfg.poolBufAtr * sA) : Math.max(soft, p.level + cfg.poolBufAtr * sA);
  }
  if (sweepExtreme !== null) soft = L ? Math.min(soft, sweepExtreme - cfg.poolBufAtr * sA) : Math.max(soft, sweepExtreme + cfg.poolBufAtr * sA);
  const minSl = pctile !== null && pctile !== undefined && pctile >= cfg.highVolPctile ? Math.max(cfg.minSlAtr, cfg.minSlAtrHighVol) : cfg.minSlAtr;
  soft = L ? Math.min(soft, price - minSl * A) : Math.max(soft, price + minSl * A); // precaution: stop at least 1.5 ATR away (2 ATR when ATR percentile >= highVolPctile)
  const softDist = Math.abs(price - soft);
  if (softDist > 3 * A) return { ...base, pass: false, rejected: "stop would be too wide (>3 ATR) once stop-hunt buffers are applied" };
  const hardDist = softDist * cfg.emergencyFactor;
  const hard = L ? price - hardDist : price + hardDist;
  const monitor = cfg.monitorCloses;
  const slOut = monitor ? soft : hard;      // level shown as "SL"
  const risk = monitor ? softDist : hardDist; // distance that targets and R:R are measured against

  const oppRaw = L
    ? [...((a.support_resistance.resistances || []).map((r) => r.level)), ...((a.liquidity?.buy_side_pools_above || []).map((x) => x.level)), a.swings?.last_swing_high?.price]
    : [...((a.support_resistance.supports || []).map((r) => r.level)), ...((a.liquidity?.sell_side_pools_below || []).map((x) => x.level)), a.swings?.last_swing_low?.price];
  const opp = [...new Set(oppRaw.filter((v) => v !== null && v !== undefined && (L ? v - price : price - v) > 0.3 * A))].sort((x, y) => (L ? x - y : y - x));
  let tp1, tp2;
  if (!opp.length) { tp1 = price + sgn * 2 * risk; tp2 = price + sgn * 3 * risk; }
  else {
    const d1 = Math.abs(opp[0] - price);
    if (d1 < cfg.minRR * risk) return { ...base, pass: false, rejected: `nearest target ${opp[0]} is only ${(d1 / risk).toFixed(2)}R away (blocked)` };
    if (d1 <= 3 * risk) {
      tp1 = opp[0];
      const nxt = opp.find((v) => Math.abs(v - price) > d1 + 0.3 * A);
      tp2 = nxt !== undefined ? nxt : price + sgn * Math.max(3 * risk, d1 * 1.5);
    } else { tp1 = price + sgn * 2 * risk; tp2 = opp[0]; }
  }
  // P5: realistic targets - cap TP1/TP2 in ATR multiples (the real ATR, not an estimate)
  const targetNotes = [];
  if (cfg.maxTp1Atr > 0 && Math.abs(tp1 - price) > cfg.maxTp1Atr * A) { tp1 = price + sgn * cfg.maxTp1Atr * A; targetNotes.push(`TP1 capped at ${cfg.maxTp1Atr} ATR`); }
  if (cfg.maxTp2Atr > 0 && Math.abs(tp2 - price) > cfg.maxTp2Atr * A) { tp2 = price + sgn * cfg.maxTp2Atr * A; targetNotes.push(`TP2 capped at ${cfg.maxTp2Atr} ATR`); }
  if (targetNotes.length && Math.abs(tp1 - price) < cfg.minRR * risk) return { ...base, pass: false, rejected: `TP1 capped at ${cfg.maxTp1Atr} ATR gives only ${(Math.abs(tp1 - price) / risk).toFixed(2)}R against the stop-hunt-safe stop - target too far for this volatility` };
  const rewardPct = (Math.abs(tp1 - price) / price) * 100;
  const riskPct = (hardDist / price) * 100; // position is ALWAYS sized on the hard stop so account risk stays <= riskPct
  if (rewardPct < cfg.minRewardPct) return { ...base, pass: false, rejected: `reward ${rewardPct.toFixed(2)}% too small vs fees` };
  const blendedRR = (Math.abs(tp1 - price) / risk + Math.abs(tp2 - price) / risk) / 2; // 50% at TP1, 50% at TP2
  if (blendedRR < cfg.minBlendedRR) return { ...base, pass: false, rejected: `blended R:R ${blendedRR.toFixed(2)} below ${cfg.minBlendedRR} with a stop-hunt-safe stop (${monitor ? "soft" : "hard"} stop ${(risk / price * 100).toFixed(2)}% away)` };

  const setup = goodSw ? "Liquidity sweep reversal" : freshChoch ? "CHoCH reversal"
    : sideways && (L ? pos <= 25 : pos >= 75) ? "Range-edge reversal"
    : !sideways && msTrend === sgn ? (freshBos ? "BOS continuation" : "Trend pullback continuation") : "Candle-trigger setup";
  // low confidence = barely passing score or 2+ warnings -> trade half size
  const lowConfidence = score < cfg.minScore + 2 || warnings.length >= 2;
  const pp = positionPlan(riskPct, lowConfidence, cfg);
  if (!pp.ok) return { ...base, pass: false, rejected: `PRECAUTION: ${pp.why}` };
  const out = {
    ...base, setup,
    entry: sig(price), sl: sig(slOut), tp1: sig(tp1), tp2: sig(tp2),
    stop_mode: monitor ? "soft-close + hard" : "hard only",
    sl_soft: monitor ? sig(soft) : null, sl_hard: sig(hard),
    rr_tp1: sig(Math.abs(tp1 - price) / risk, 3), rr_blended: sig(blendedRR, 3),
    risk_pct: sig(riskPct, 3), soft_risk_pct: sig((softDist / price) * 100, 3), reward_pct: sig(rewardPct, 3),
    loss_at_soft_exit_pct: monitor ? sig((pp.plan.account_risk_pct || 0) / cfg.emergencyFactor, 3) : null,
    position: pp.plan,
    atr14: sig(A), sl_atr: sig(risk / A, 3), tp1_atr: sig(Math.abs(tp1 - price) / A, 3), tp2_atr: sig(Math.abs(tp2 - price) / A, 3),
    target_notes: targetNotes,
    entry_valid_candles: cfg.entryExpiryCandles,
    cancel_if_price_beyond: sig(price + sgn * cfg.cancelRunAtr * A),
  };
  if (score < cfg.minScore) return { ...out, pass: false, rejected: `score ${score} below minimum ${cfg.minScore}` };
  return { ...out, pass: true, rejected: null };
}

function evaluateSetup(a, opts = {}) {
  const cfg = {
    minScore: opts.minScore ?? 10, minRR: opts.minRR ?? 1.5, minRewardPct: opts.minRewardPct ?? 0.25,
    // precautions
    minSlAtr: opts.minSlAtr ?? 1.5,        // stop at least this many ATR away
    minSlAtrHighVol: opts.minSlAtrHighVol ?? 2.0, highVolPctile: opts.highVolPctile ?? 90, // ... and this many when ATR percentile >= highVolPctile
    minRelVol: opts.minRelVol ?? 0.5,      // skip dead volume
    spikeAtr: opts.spikeAtr ?? 2.0,        // skip right after a spike candle (range in ATR)
    maxChaseAtr: opts.maxChaseAtr ?? 0.8,  // do not chase past the confirmation close
    riskPct: opts.riskPct ?? 2,            // % of account risked per trade
    maxLeverage: opts.maxLeverage ?? 10,
    market: opts.market ?? "futures",
    symbol: opts.symbol ?? null,
    stockPerps: opts.stockPerps ?? [],
    usOpenGuardMin: opts.usOpenGuardMin ?? 15,
    // stop-hunt guard (calibrated profile, agreed by Claude + Gemini after the TAIKO / POWER stop-outs)
    noTradePctile: opts.noTradePctile ?? 95,        // ATR percentile >= this => no trade (0 = off)
    shockTrMult: opts.shockTrMult ?? 3.5,           // any of last 12 candles > this x median range => no trade (0 = off)
    extRsi: opts.extRsi ?? 78, extVwapAtr: opts.extVwapAtr ?? 3.5, // parabolic: RSI beyond AND this many ATR from VWAP
    extendedVwapAtr: opts.extendedVwapAtr ?? 0,     // OPTIONAL: price this many ATR from VWAP => wait for pullback (0 = off; it over-blocks healthy trends)
    slBuf: opts.slBuf ?? [0.5, 0.75, 1.5],          // buffer (x stressed ATR) beyond the 12/24-candle extreme: ATR pctile <50 / 50-80 / 80-95
    poolMinTouches: opts.poolMinTouches ?? 3, poolBufAtr: opts.poolBufAtr ?? 0.75,
    emergencyFactor: opts.emergencyFactor ?? 1.5,   // hard stop = this x soft stop distance
    minBlendedRR: opts.minBlendedRR ?? 1.8,         // 50% TP1 / 50% TP2 blended R:R on the stop actually used
    monitorCloses: opts.monitorCloses ?? true,      // true: soft close-stop + hard stop; false: hard stop only (R:R measured on it)
    // post-mortem precautions (TRUMP / LTC / TRX review)
    maxRsi: opts.maxRsi ?? 70,                      // longs: block RSI above this (shorts: below 100 - this). 0 = off
    blockOppWarnings: opts.blockOppWarnings ?? true, // block on opposite engulfing/evening star/marubozu, opposite sweep, opposite RSI divergence
    minDiGap: opts.minDiGap ?? 5, maxBiasConflicts: opts.maxBiasConflicts ?? 3, // block when >= this many of: wrong side of EMA20, VWAP, weak DI gap, opposite MACD cross. 0 = off
    maxTp1Atr: opts.maxTp1Atr ?? 3, maxTp2Atr: opts.maxTp2Atr ?? 5, // cap targets in ATR multiples. 0 = off
    entryExpiryCandles: opts.entryExpiryCandles ?? 6, cancelRunAtr: opts.cancelRunAtr ?? 1.5,
    // loss post-mortem (1000PEPE long / EDEN short, 2026-12-17)
    emaAlignBlock: opts.emaAlignBlock ?? true,           // block when price is on the wrong side of BOTH EMA20 and EMA50 without a fresh CHoCH
    blockSidewaysMid: opts.blockSidewaysMid ?? true,     // block mid-range entries in a "SIDEWAYS (strong)" regime
    spikeCooldownRelVol: opts.spikeCooldownRelVol ?? 3,  // block if a >= this x volume candle printed in the last 12 candles and volume is now < 1x. 0 = off
  };
  const long = scoreDirection(a, "long", cfg);
  const short = scoreDirection(a, "short", cfg);
  const passing = [long, short].filter((r) => r.pass).sort((x, y) => y.score - x.score);
  return { signal: passing[0] || null, long, short };
}
// ---------- Bharat Jhunjhunwala Bollinger Band playbook (setups A-D) ----------
function cci(cs, period = 20) {
  const tp = cs.map((c) => (c.h + c.l + c.c) / 3);
  return tp.map((v, i) => {
    if (i < period - 1) return null;
    const w = tp.slice(i - period + 1, i + 1), m = mean(w), md = mean(w.map((x) => Math.abs(x - m)));
    return md ? (v - m) / (0.015 * md) : 0;
  });
}

// cs = CLOSED candles only. Signals are judged on the last closed candle (never mid-candle).
function jbbScan(cs, intervalMs) {
  const n = cs.length, i = n - 1;
  if (n < 80) return [];
  const closes = cs.map((c) => c.c);
  const bb = bollinger(closes, 20, 2), R = rsi(closes, 14), C = cci(cs, 20);
  const A = atr(cs, 14)[i], e50 = ema(closes, 50)[i];
  const c = cs[i];
  const avgVol = mean(cs.slice(i - 20, i).map((x) => x.v));
  const relVol = avgVol ? c.v / avgVol : 0;
  let squeeze = false; // was there a squeeze in the 10 candles before this one?
  for (let k = i - 10; k < i; k++) {
    const p = pctRank(bb.bw.slice(0, k + 1), bb.bw[k], 100);
    if (p !== null && p <= 20) squeeze = true;
  }
  const vw = intervalMs < 86400e3 ? sessionVwap(cs, intervalMs) : null;
  const out = [];

  for (const dir of ["long", "short"]) {
    const L = dir === "long", s = L ? 1 : -1;
    const band = L ? bb.up : bb.lo, far = L ? bb.lo : bb.up;
    const ext = (x) => (L ? x.l : x.h);                 // swing extreme against the trade
    const worst = (a) => (L ? Math.min(...a) : Math.max(...a));
    const withDir = (x) => s * (x.c - x.o) > 0;
    const add = (id, setup, sl, tp1, tp2, reasons, exit) => {
      const entry = c.c;
      if (s * (entry - sl) < A) sl = entry - s * A;     // never tighter than 1 ATR
      const risk = Math.abs(entry - sl);
      if (risk > 4 * A) return;                          // stop too wide, skip
      const t1 = typeof tp1 === "function" ? tp1(entry, risk) : tp1;
      let t2 = typeof tp2 === "function" ? tp2(entry, risk) : tp2;
      if (!(s * (t1 - entry) >= 0.8 * risk)) return;     // first target must pay for the risk
      if (!(s * (t2 - t1) > 0)) t2 = t1 + s * risk;
      out.push({ id, setup, direction: dir, entry, sl, tp1: t1, tp2: t2, atr: A, reasons, exit });
    };
    const breakout = withDir(c) && s * (c.c - band[i]) > 0 && Math.abs(c.c - c.o) >= 0.5 * (c.h - c.l) && s * (closes[i - 1] - band[i - 1]) <= 0;
    const rsiOk = L ? R[i] >= 60 : R[i] <= 40;

    // Setup C: intraday BB + VWAP + 50 EMA (5m / 15m). The 1h trend is checked by the caller.
    if ((intervalMs === 300e3 || intervalMs === 900e3) && vw && squeeze && breakout && rsiOk && relVol >= 1.2 &&
        s * (c.c - vw.value) > 0 && s * (c.c - e50) > 0) {
      const anchors = [vw.value, bb.mid[i]].filter((x) => s * (c.c - x) > 0);
      const stop = (L ? Math.max(...anchors) : Math.min(...anchors)) - s * 0.1 * A;
      add("C", "JBB-C Intraday BB+VWAP+RSI breakout", stop, c.c + s * 2 * A, c.c + s * 3 * A,
        ["squeeze breakout", `RSI ${R[i].toFixed(0)}`, `volume ${relVol.toFixed(1)}x`, "right side of VWAP and EMA50"],
        "Scale out at 2-3 ATR or trail the middle band");
    }
    // Setup A: squeeze + RSI breakout (short side is the mirror image)
    if (squeeze && breakout && rsiOk && relVol >= 1.5) {
      add("A", "JBB-A Squeeze breakout", ext(c) - s * 0.1 * A, (e, r) => e + s * 1.5 * r, (e, r) => e + s * 3 * r,
        ["bands squeezed", "close outside the band", `RSI ${R[i].toFixed(0)}`, `volume ${relVol.toFixed(1)}x`],
        `Trail: exit on a candle close ${L ? "below" : "above"} the 20 SMA (targets are only reference points)`);
    }
    // Setup B: W (or M) pattern with RSI divergence
    let j = i - 1;
    for (let k = i - 6; k < i; k++) if (s * (ext(cs[j]) - ext(cs[k])) > 0) j = k;       // second low/high
    let f = j - 5;
    for (let k = Math.max(20, j - 30); k <= j - 5; k++) if (s * (ext(cs[f]) - ext(cs[k])) > 0) f = k; // first
    const pierced = s * (ext(cs[f]) - far[f]) < 0, inside = s * (ext(cs[j]) - far[j]) >= 0;
    const equalOrLower = s * (ext(cs[j]) - ext(cs[f])) <= 0.3 * A;
    if (pierced && inside && equalOrLower && s * (R[j] - R[f]) > 2) {
      let k = j;
      while (k < i && !(withDir(cs[k]) && s * (cs[k].c - far[k]) > 0)) k++;
      const lvl = k < i ? (L ? cs[k].h : cs[k].l) : null;
      const firstBreak = lvl !== null && s * (c.c - lvl) > 0 && cs.slice(k + 1, i).every((x) => s * (x.c - lvl) <= 0);
      if (firstBreak) {
        add("B", L ? "JBB-B W-pattern bounce" : "JBB-B M-pattern reversal",
          worst(cs.slice(f, i + 1).map(ext)) - s * 0.1 * A,
          (e, r) => (s * (bb.mid[i] - e) >= r ? bb.mid[i] : e + s * r), band[i],
          [`${L ? "bullish" : "bearish"} RSI divergence`, "second swing held inside the band", "confirmation candle broken"],
          "TP1 = 20 SMA / 1R, TP2 = opposite band");
      }
    }
    // Setup D: BB + CCI mean reversion
    const p = i - 1;
    const punctured = s * (ext(cs[p]) - far[p]) < 0 && s * C[p] <= -100;
    const hooked = s * (C[i] - C[p]) > 0 && s * C[i] > -100 && s * (c.c - far[i]) > 0;
    const rejection = withDir(c) && s * (c.c - (c.h + c.l) / 2) > 0;
    if (punctured && hooked && rejection) {
      add("D", "JBB-D BB+CCI reversal", worst([ext(cs[p]), ext(c)]) - s * 0.1 * A, bb.mid[i], band[i],
        ["band puncture", `CCI hook ${C[p].toFixed(0)} -> ${C[i].toFixed(0)}`, "rejection candle back inside"],
        "T1 = middle band, T2 = opposite band");
    }
  }
  const order = "CABD";
  return out.sort((x, y) => order.indexOf(x.id) - order.indexOf(y.id));
}
// ---------- S/R + liquidity: real vs fake breakout (setups E, F) ----------
// Levels = clusters of swing highs/lows (3 candles each side). Stops (liquidity) rest just beyond them.
function lsLevels(cs, upto, A) {
  const piv = [];
  for (let k = Math.max(3, upto - 200); k <= upto - 3; k++) {
    const w = cs.slice(k - 3, k + 4);
    if (cs[k].h >= Math.max(...w.map((x) => x.h))) piv.push({ p: cs[k].h, k });
    if (cs[k].l <= Math.min(...w.map((x) => x.l))) piv.push({ p: cs[k].l, k });
  }
  piv.sort((a, b) => a.p - b.p);
  const groups = [];
  for (const x of piv) {
    const g = groups[groups.length - 1];
    if (g && x.p - g[0].p <= 0.5 * A) g.push(x); else groups.push([x]);
  }
  return groups.map((g) => {
    const ks = g.map((x) => x.k).sort((a, b) => a - b);
    const touches = ks.filter((k, n) => n === 0 || k - ks[n - 1] > 3).length; // neighbours count once
    return { lo: g[0].p, hi: g[g.length - 1].p, price: mean(g.map((x) => x.p)), touches };
  });
}

// cs = CLOSED candles only
function lsScan(cs) {
  const n = cs.length, i = n - 1;
  if (n < 80) return [];
  const A = atr(cs, 14)[i], c = cs[i];
  const relVol = (k) => { const v = mean(cs.slice(k - 20, k).map((x) => x.v)); return v ? cs[k].v / v : 0; };
  const out = [];
  const add = (dir, id, setup, sl, levels, reasons) => {
    const s = dir === "long" ? 1 : -1, entry = c.c;
    if (s * (entry - sl) < A) sl = entry - s * A;
    const risk = Math.abs(entry - sl);
    if (risk > 4 * A) return;
    // price reacts at the next liquidity level, so targets are those levels
    const ahead = levels.filter((z) => z.touches >= 2)
      .map((z) => (s > 0 ? z.lo : z.hi)).filter((x) => s * (x - entry) > 0)
      .sort((a, b) => s * (a - b));
    if (ahead.length && s * (ahead[0] - entry) < 1.2 * risk) return; // wall too close
    const tp1 = ahead[0] ?? entry + s * 1.5 * risk;
    const tp2 = ahead[1] ?? tp1 + s * risk;
    out.push({ id, setup, direction: dir, entry, sl, tp1, tp2, atr: A, reasons,
      exit: ahead.length ? "Targets sit at the next liquidity levels" : "No level ahead: targets are R multiples" });
  };

  for (const dir of ["long", "short"]) {
    const s = dir === "long" ? 1 : -1;
    const tip = (x) => (s > 0 ? x.l : x.h);        // wick on the stop side
    const front = (x) => (s > 0 ? x.h : x.l);

    // E: FAKE breakout / SL hunt. A sudden poke past a level, then a close back inside.
    for (const p of [i, i - 1]) {
      const levels = lsLevels(cs, p - 1, A);
      const hit = levels.filter((z) => {
        const edge = s > 0 ? z.lo : z.hi;          // long: support, short: resistance
        return z.touches >= 2 && s * (edge - tip(cs[p])) >= 0.1 * A && s * (cs[p].c - edge) > 0 &&
          cs.slice(p - 20, p).every((x) => s * (x.c - edge) >= 0); // was not already broken
      }).sort((a, b) => b.touches - a.touches)[0];
      if (!hit) continue;
      const edge = s > 0 ? hit.lo : hit.hi;
      const wick = s > 0 ? Math.min(cs[p].o, cs[p].c) - cs[p].l : cs[p].h - Math.max(cs[p].o, cs[p].c);
      const rejected = wick >= 0.4 * (cs[p].h - cs[p].l);
      const confirmed = p === i
        ? s * (c.c - c.o) > 0 && relVol(i) >= 1.2
        : s * (c.c - c.o) > 0 && s * (c.c - front(cs[p])) > 0; // next candle breaks the sweep candle
      if (!rejected || !confirmed) continue;
      const extreme = s > 0 ? Math.min(cs[p].l, c.l) : Math.max(cs[p].h, c.h);
      add(dir, "E", `LS-E Fake breakout / SL hunt at ${s > 0 ? "support" : "resistance"}`, extreme - s * 0.2 * A, levels,
        [`level ${sig(edge)} tested ${hit.touches}x`, "liquidity swept, closed back inside", `volume ${relVol(p).toFixed(1)}x`]);
      break;
    }

    // F: REAL breakout. Level tested many times, strong close beyond it, entry on the first retest.
    for (let b = i - 1; b >= i - 8; b--) {
      const levels = lsLevels(cs, b - 1, A);
      const z = levels.filter((v) => {
        const edge = s > 0 ? v.hi : v.lo;          // long: resistance broken upward
        return v.touches >= 3 && s * (cs[b].c - edge) > 0.2 * A && s * (cs[b - 1].c - edge) <= 0.2 * A;
      }).sort((x, y) => y.touches - x.touches)[0];
      if (!z) continue;
      const edge = s > 0 ? z.hi : z.lo, x = cs[b];
      const strong = s * (x.c - x.o) > 0 && Math.abs(x.c - x.o) >= 0.6 * (x.h - x.l) && relVol(b) >= 1.5;
      const between = cs.slice(b + 1, i);
      const held = between.every((q) => s * (q.c - edge) > 0);
      const firstRetest = between.every((q) => s * (tip(q) - edge) > 0.25 * A) && s * (tip(c) - edge) <= 0.25 * A;
      if (strong && held && firstRetest && s * (c.c - edge) > 0 && s * (c.c - c.o) > 0) {
        add(dir, "F", "LS-F Real breakout + retest", (s > 0 ? Math.min(c.l, edge) : Math.max(c.h, edge)) - s * 0.3 * A, levels,
          [`level ${sig(edge)} tested ${z.touches}x before break`, `breakout volume ${relVol(b).toFixed(1)}x`, "retest held"]);
      }
      break;
    }
  }
  return out;
}

// marked levels for analyze_coin
function lsMap(cs) {
  if (cs.length < 80) return null;
  const i = cs.length - 1, A = atr(cs, 14)[i], last = cs[i].c;
  const z = lsLevels(cs, i, A).filter((v) => v.touches >= 2)
    .map((v) => ({ level: sig(v.price), touches: v.touches }));
  return {
    resistance_stops_above: z.filter((v) => v.level > last).slice(0, 4),
    support_stops_below: z.filter((v) => v.level < last).slice(-4).reverse(),
    signals: lsScan(cs),
  };
}
// ===== TA END =====

// =====================================================================
// BINANCE TRANSPORT: route failover (direct -> relay servers), ban memory, short cache
// Binance 418/429 bans are per IP, so the failover is per route (outgoing IP), not per API key.
// Env: BINANCE_RELAY_URLS = comma list of other deployments of this server (other Render region/account)
//      RELAY_KEY          = shared secret (same value on this server and on every relay)
//      BINANCE_CACHE_SEC  = cache for public market data (default 15, 0 = off)
// =====================================================================
const BINANCE_HOSTS = new Set([HOSTS.binanceSpot, HOSTS.binanceFutures, HOSTS.binanceApi].map((h) => new URL(h).hostname));
const isBinanceUrl = (u) => { try { return BINANCE_HOSTS.has(new URL(u).hostname); } catch { return false; } };
const KLINE_CACHE_MS = (() => { const n = Number(process.env.BINANCE_KLINE_CACHE_SEC ?? 45); return (Number.isFinite(n) && n >= 0 ? n : 45) * 1000; })();
const BIN_CACHE_MS = (() => { const n = Number(process.env.BINANCE_CACHE_SEC ?? 15); return (Number.isFinite(n) && n >= 0 ? n : 15) * 1000; })();
const RELAY_URLS = String(process.env.BINANCE_RELAY_URLS || "").split(",").map((x) => x.trim().replace(/\/+$/, "")).filter(Boolean);
const RELAY_KEY = String(process.env.RELAY_KEY || "").trim();
const BIN_ROUTES = [{ name: "direct", relay: null }, ...RELAY_URLS.map((u, i) => ({ name: `relay${i + 1}`, relay: u }))];
const routeState = new Map();   // route name -> { until, reason, fails }
const recentErrors = [];        // last 30 Binance route/ticker errors, shown in /binance-status and server_status
function recordErr(where, url, why) {
  let path = String(url || "");
  try { const u = new URL(path); path = u.pathname + (u.search ? "?" + u.search.slice(1, 60) : ""); } catch { /* keep raw */ }
  recentErrors.push({ at: new Date().toISOString().slice(11, 19) + "Z", where, path: path.slice(0, 90), why: String(why).slice(0, 220) });
  if (recentErrors.length > 30) recentErrors.shift();
}
const binCache = new Map();     // url -> { exp, data }
const binInflight = new Map();  // url -> Promise (dedupes identical parallel requests)
const safeEq = (a, b) => { const x = Buffer.from(String(a)), y = Buffer.from(String(b)); return x.length === y.length && crypto.timingSafeEqual(x, y); };

async function rawFetch(url, headers = {}, timeoutMs = 15000) {
  const res = await fetch(url, { headers: { "User-Agent": "Mozilla/5.0", ...headers }, signal: AbortSignal.timeout(timeoutMs) });
  const text = await res.text();
  return { status: res.status, ok: res.ok, text, headers: res.headers };
}

function banMsFrom(status, text, headers) {
  const m = /banned until (\d{10,13})/.exec(text || "");
  if (m) { let t = Number(m[1]); if (t < 1e12) t *= 1000; return Math.min(Math.max(t - Date.now(), 5000), 3 * 86400e3); }
  const ra = Number(headers?.get?.("retry-after"));
  if (Number.isFinite(ra) && ra > 0) return Math.min(ra * 1000, 3600e3);
  if (status === 418) return 120e3;
  if (status === 429) return 60e3;
  if (status === 403 || status === 451) return 600e3;
  return 15e3;
}

const epOf = (u) => { try { return new URL(u).pathname; } catch { return ""; } };
function markRoute(route, ms, reason, scope = "") {
  const key = scope ? `${route.name}:${scope}` : route.name;
  const prev = routeState.get(key);
  routeState.set(key, { until: Date.now() + ms, reason, fails: (prev?.fails || 0) + 1 });
  console.warn(`[binance] ${key} paused ${Math.round(ms / 1000)}s: ${reason}`);
}

// ---- request-weight limiter: our own direct Binance calls never exceed BINANCE_WEIGHT_BUDGET per minute
const W_BUDGET = Number(process.env.BINANCE_WEIGHT_BUDGET) > 0 ? Number(process.env.BINANCE_WEIGHT_BUDGET) : 1000;   // Binance limit is 2400/min
const wLog = [];
let lastUsedHeader = { v: 0, at: 0 };
function weightOf(url) {
  let u;
  try { u = new URL(url); } catch { return 5; }
  const p = u.pathname, q = u.searchParams;
  const fut = u.hostname === new URL(HOSTS.binanceFutures).hostname;
  if (p.endsWith("/klines")) { const l = Number(q.get("limit") || 500); return !fut ? 2 : l < 100 ? 1 : l < 500 ? 2 : l <= 1000 ? 5 : 10; }
  if (p.endsWith("/ticker/24hr")) return fut ? (q.has("symbol") ? 1 : 40) : (q.has("symbol") ? 2 : 80);
  if (p.endsWith("/exchangeInfo")) return fut ? 1 : 20;
  if (p.endsWith("/account")) return 20;
  if (p.endsWith("/depth")) return fut ? 20 : 50;
  if (p.endsWith("/aggTrades")) return fut ? 20 : 4;
  return 5;
}
function wUsed() {
  const cut = Date.now() - 60000;
  while (wLog.length && wLog[0].t < cut) wLog.shift();
  return wLog.reduce((a, x) => a + x.w, 0);
}
async function acquireWeight(w, maxWaitMs = 15000) {
  const start = Date.now();
  for (;;) {
    const used = wUsed();
    if (used + w <= W_BUDGET) { wLog.push({ t: Date.now(), w }); return; }
    const wait = wLog.length ? wLog[0].t + 60000 - Date.now() + 20 : 1000;
    if (Date.now() - start + wait > maxWaitMs) {
      const e = new Error(`weight budget ${used}/${W_BUDGET} per minute used up`);
      e.budget = true; e.pauseMs = Math.min(Math.max(wait, 1000), 30000);
      throw e;
    }
    await new Promise((r) => setTimeout(r, Math.min(wait, 2000)));
  }
}
async function directFetch(url, headers = {}) {
  await acquireWeight(weightOf(url));
  const r = await rawFetch(url, headers);
  const uw = Number(r.headers.get("x-mbx-used-weight-1m"));
  if (Number.isFinite(uw)) lastUsedHeader = { v: uw, at: Date.now() };
  return r;
}

async function viaRoute(route, url, headers) {
  if (!route.relay) return directFetch(url, headers);
  const r = await rawFetch(`${route.relay}/relay?u=${encodeURIComponent(url)}`, { "x-relay-key": RELAY_KEY, ...headers }, 60000);   // free relays may need ~50s to wake up
  if (r.headers.get("x-relay-upstream") !== "1") {
    const e = new Error(`relay problem HTTP ${r.status}: ${r.text.slice(0, 120)}`);
    e.relayDown = true;
    throw e;
  }
  return r;
}

const isRouteLevel = (status) => status === 418 || status === 429 || status === 403 || status === 451 || status >= 500;

let dataKeyRR = 0;
function pickDataKey() {
  if (process.env.BINANCE_DATA_USE_KEY === "0") return null;
  const now = Date.now();
  const pool = binanceKeyPool().filter((k) => (keyBadUntil.get(k.name) || 0) <= now);
  return pool.length ? pool[dataKeyRR++ % pool.length] : null;
}
const keyRejected = (r) => r.status === 401 || /"code":\s*-(2014|2015|2008)/.test(r.text || "");

async function binanceRequest(url, { headers = {}, cacheMs = 0, dataKey = false } = {}) {
  if (cacheMs > 0) {
    const c = binCache.get(url);
    if (c && c.exp > Date.now()) return c.data;
    const inflight = binInflight.get(url);
    if (inflight) return inflight;
  }
  const job = (async () => {
    const errs = [];
    for (const route of BIN_ROUTES) {
      const ep = epOf(url);
      const st = [routeState.get(route.name), routeState.get(`${route.name}:${ep}`)].find((x) => x && x.until > Date.now());
      if (st) { errs.push(`${route.name}: paused ${Math.ceil((st.until - Date.now()) / 60000)}min (${st.reason})`); continue; }
      let r;
      try {
        const dk = dataKey && !headers["X-MBX-APIKEY"] ? pickDataKey() : null;   // public data also carries a Render env key
        r = await viaRoute(route, url, dk ? { ...headers, "X-MBX-APIKEY": dk.key } : headers);
        if (dk && keyRejected(r)) {
          keyBadUntil.set(dk.name, Date.now() + 10 * 60e3);
          console.warn(`[binance] data key ${dk.name} rejected for market data, retrying keyless`);
          r = await viaRoute(route, url, headers);
        }
      } catch (e) {
        markRoute(route, e.budget ? e.pauseMs : e.relayDown ? 60e3 : 15e3, e.message);
        recordErr(route.name, url, e.message);
        errs.push(`${route.name}: ${e.message}`);
        continue;
      }
      if (isRouteLevel(r.status)) {
        const ms = banMsFrom(r.status, r.text, r.headers);
        const why = `HTTP ${r.status} ${String(r.text).slice(0, 120)}`;
        markRoute(route, ms, why, ep);
        recordErr(route.name, url, why);
        errs.push(`${route.name}: ${why}`);
        continue;
      }
      let data;
      try { data = JSON.parse(r.text); } catch {
        recordErr(route.name, url, `non-JSON HTTP ${r.status}: ${String(r.text).slice(0, 120)}`);
        const e = new Error(`HTTP ${r.status}: ${String(r.text).slice(0, 200)}`); e.status = r.status; throw e;
      }
      if (!r.ok) {
        recordErr(route.name, url, `HTTP ${r.status}: ${JSON.stringify(data).slice(0, 160)}`);
        const e = new Error(`HTTP ${r.status}: ${JSON.stringify(data).slice(0, 300)}`); e.status = r.status; e.body = data; throw e;
      }
      routeState.delete(route.name);
      routeState.delete(`${route.name}:${ep}`);
      if (!route.relay && lastUsedHeader.v >= 1800 && Date.now() - lastUsedHeader.at < 5000) markRoute(route, 30e3, `Binance reports used weight ${lastUsedHeader.v}/2400, cooling down`);
      if (cacheMs > 0) {
        binCache.set(url, { exp: Date.now() + cacheMs, data });
        while (binCache.size > 400) binCache.delete(binCache.keys().next().value);
      }
      return data;
    }
    throw new Error(`Binance all routes failed: ${errs.join(" | ")}`);
  })();
  if (cacheMs > 0) {
    binInflight.set(url, job);
    job.then(() => binInflight.delete(url), () => binInflight.delete(url));
  }
  return job;
}

// Signed (account) calls: key pool BINANCE_API_KEY/_SECRET, then _2, _3, _4. Rotates only on key-level errors.
function binanceKeyPool() {
  const pool = [];
  for (const sfx of ["", "_2", "_3", "_4"]) {
    const key = process.env[`BINANCE_API_KEY${sfx}`]?.trim();
    const secret = process.env[`BINANCE_API_SECRET${sfx}`]?.trim();
    if (key && secret) pool.push({ name: sfx ? `key${sfx.slice(1)}` : "key1", key, secret });
  }
  return pool;
}
const keyBadUntil = new Map();
async function binanceSignedGet(path, params = "") {
  const pool = binanceKeyPool();
  if (!pool.length) throw new Error("BINANCE_API_KEY ya BINANCE_API_SECRET Render mein set nahi hai.");
  const now = Date.now();
  const ordered = [...pool.filter((k) => (keyBadUntil.get(k.name) || 0) <= now), ...pool.filter((k) => (keyBadUntil.get(k.name) || 0) > now)];
  const errs = [];
  for (const k of ordered) {
    const query = `${params}${params ? "&" : ""}recvWindow=10000&timestamp=${Date.now()}`;
    const signature = crypto.createHmac("sha256", k.secret).update(query).digest("hex");
    try {
      const data = await binanceRequest(`${HOSTS.binanceApi}${path}?${query}&signature=${signature}`, { headers: { "X-MBX-APIKEY": k.key } });
      keyBadUntil.delete(k.name);
      return { keyName: k.name, data };
    } catch (e) {
      errs.push(`${k.name}: ${e.message}`);
      const keyLevel = e.status === 401 || [-2014, -2015, -2008, -1022].includes(e.body?.code);
      if (keyLevel) { keyBadUntil.set(k.name, Date.now() + 10 * 60e3); continue; }
      break; // IP/route-level or request error: another key would fail the same way
    }
  }
  throw new Error(errs.join(" | "));
}

// =====================================================================
// DATA LAYER (Binance first, Bybit fallback)
// =====================================================================
async function fetchJson(url) {
  if (isBinanceUrl(url)) {
    const isK = url.includes("/klines");
    const ms = isK ? (/[?&]endTime=/.test(url) ? 600000 : KLINE_CACHE_MS) : BIN_CACHE_MS;
    return binanceRequest(url, { cacheMs: ms, dataKey: true });
  }
  const res = await fetch(url, { headers: { "User-Agent": "Mozilla/5.0" }, signal: AbortSignal.timeout(15000) });
  const text = await res.text();
  let data;
  try {
    data = JSON.parse(text);
  } catch {
    throw new Error(`HTTP ${res.status}: ${text.slice(0, 200)}`);
  }
  if (!res.ok) throw new Error(`HTTP ${res.status}: ${JSON.stringify(data).slice(0, 300)}`);
  return data;
}

function normalizeSymbol(input) {
  const s = String(input)
    .trim()
    .toUpperCase()
    .replace(/:.*$/, "")
    .replace(/\.P$/, "")
    .replace(/[^A-Z0-9]/g, "");
  if (!s) throw new Error("symbol is empty");
  return /(USDT|USDC|FDUSD|BUSD)$/.test(s) ? s : `${s}USDT`;
}

async function mapLimit(items, limit, fn) {
  const out = new Array(items.length).fill(null);
  let idx = 0;
  const workers = Array.from({ length: Math.min(limit, items.length) }, async () => {
    while (true) {
      const k = idx++;
      if (k >= items.length) break;
      try {
        out[k] = await fn(items[k], k);
      } catch {
        out[k] = null;
      }
    }
  });
  await Promise.all(workers);
  return out;
}

// ---- websocket 24h ticker feed (!miniTicker@arr): top-mover ranking without any REST weight
const WS_ENABLED = process.env.BINANCE_WS !== "0";
const WS_URLS = {
  futures: process.env.BINANCE_WS_FUTURES_URL || "wss://fstream.binance.com/market/ws/!miniTicker@arr",   // routed /market path (legacy /ws retired 2026-04-23)
  spot: process.env.BINANCE_WS_SPOT_URL || "wss://data-stream.binance.vision/ws/!miniTicker@arr",
};
const mkWs = () => ({ map: new Map(), lastMsg: 0, openedAt: 0, ws: null, status: "idle", err: null, reconnects: 0, started: false, backoff: 1000 });
const wsTick = { futures: mkWs(), spot: mkWs() };
async function wsCtor() {
  if (globalThis.WebSocket) return globalThis.WebSocket;
  try { return (await import("ws")).default; } catch { return null; }
}
async function startTickerWs(market) {
  const st = wsTick[market];
  if (!WS_ENABLED || !st || st.started) return;
  st.started = true;
  const WS = await wsCtor();
  if (!WS) { st.status = "unavailable: this Node has no WebSocket (add the 'ws' package or use Node 22+)"; return; }
  const connect = () => {
    st.status = "connecting";
    let ws;
    try { ws = new WS(WS_URLS[market]); } catch (e) { st.status = "reconnecting"; st.err = e.message; setTimeout(connect, st.backoff); st.backoff = Math.min(st.backoff * 2, 30000); return; }
    st.ws = ws;
    ws.addEventListener("open", () => { st.status = "open"; st.openedAt = Date.now(); st.backoff = 1000; st.err = null; });
    ws.addEventListener("message", (ev) => {
      try {
        const arr = JSON.parse(String(ev.data));
        if (!Array.isArray(arr)) return;
        for (const t of arr) { const c = +t.c, o = +t.o; st.map.set(t.s, { symbol: t.s, last: c, high: +t.h, low: +t.l, quoteVol: +t.q, pct: o > 0 ? (c / o - 1) * 100 : NaN }); }
        st.lastMsg = Date.now();
      } catch { /* ignore bad frame */ }
    });
    const retry = (why) => {
      if (st.status === "reconnecting") return;
      st.status = "reconnecting"; st.err = why || st.err; st.reconnects++;
      try { ws.close(); } catch { /* already closed */ }
      setTimeout(connect, st.backoff);
      st.backoff = Math.min(st.backoff * 2, 30000);
    };
    ws.addEventListener("close", () => retry("closed"));
    ws.addEventListener("error", (e) => retry(e?.message || "error"));
  };
  connect();
  setInterval(() => {
    if (st.status === "open" && Date.now() - Math.max(st.lastMsg, st.openedAt) > 45000) {
      st.err = "no data for 45s - reconnecting (check the stream URL)";
      try { st.ws.close(); } catch { /* ignore */ }
    }
  }, 15000).unref?.();
}
function wsSnapshot(market) {
  const st = wsTick[market];
  return st && st.map.size >= 50 && Date.now() - st.lastMsg < 15000 ? [...st.map.values()] : null;
}

async function getTickers(market) {
  const errs = [];
  if (market === "futures" || market === "spot") {
    startTickerWs(market).catch(() => {});
    const snap = wsSnapshot(market);
    if (snap) return { source: `Binance ${market} (websocket)`, tickers: snap.map((t) => ({ ...t })) };
  }
  try {
    const url = market === "futures" ? `${HOSTS.binanceFutures}/fapi/v1/ticker/24hr` : `${HOSTS.binanceSpot}/api/v3/ticker/24hr`;
    const data = await fetchJson(url);
    if (!Array.isArray(data)) throw new Error(JSON.stringify(data).slice(0, 200));
    return {
      source: `Binance ${market}`,
      tickers: data.map((t) => ({
        symbol: t.symbol, last: parseFloat(t.lastPrice), pct: parseFloat(t.priceChangePercent),
        high: parseFloat(t.highPrice), low: parseFloat(t.lowPrice), quoteVol: parseFloat(t.quoteVolume),
      })),
    };
  } catch (e) {
    errs.push(`Binance: ${e.message}`);
    recordErr("getTickers", `${market} 24hr ticker`, e.message);
  }
  try {
    const category = market === "futures" ? "linear" : "spot";
    const data = await fetchJson(`${HOSTS.bybit}/v5/market/tickers?category=${category}`);
    const list = data?.result?.list;
    if (!Array.isArray(list) || !list.length) throw new Error(JSON.stringify(data).slice(0, 200));
    return {
      source: `Bybit ${category} (Binance fallback)`,
      tickers: list.map((t) => ({
        symbol: t.symbol, last: parseFloat(t.lastPrice), pct: parseFloat(t.price24hPcnt) * 100,
        high: parseFloat(t.highPrice24h), low: parseFloat(t.lowPrice24h), quoteVol: parseFloat(t.turnover24h),
      })),
    };
  } catch (e) {
    errs.push(`Bybit: ${e.message}`);
  }
  throw new Error(errs.join(" | "));
}

async function getTicker(symbol, market) {
  if (market === "futures" || market === "spot") {
    startTickerWs(market).catch(() => {});
    const w = wsTick[market]?.map.get(symbol);
    if (w && Date.now() - wsTick[market].lastMsg < 15000 && Number.isFinite(w.pct)) return { pct: w.pct, high: w.high, low: w.low, quoteVol: w.quoteVol };
  }
  try {
    const url = market === "futures" ? `${HOSTS.binanceFutures}/fapi/v1/ticker/24hr?symbol=${symbol}` : `${HOSTS.binanceSpot}/api/v3/ticker/24hr?symbol=${symbol}`;
    const t = await fetchJson(url);
    return { pct: parseFloat(t.priceChangePercent), high: parseFloat(t.highPrice), low: parseFloat(t.lowPrice), quoteVol: parseFloat(t.quoteVolume) };
  } catch {
    /* try bybit */
  }
  try {
    const category = market === "futures" ? "linear" : "spot";
    const data = await fetchJson(`${HOSTS.bybit}/v5/market/tickers?category=${category}&symbol=${symbol}`);
    const t = data?.result?.list?.[0];
    if (!t) return null;
    return { pct: parseFloat(t.price24hPcnt) * 100, high: parseFloat(t.highPrice24h), low: parseFloat(t.lowPrice24h), quoteVol: parseFloat(t.turnover24h) };
  } catch {
    return null;
  }
}

async function getKlinesRest(symbol, interval, limit, market) {
  const errs = [];
  try {
    const url =
      market === "futures"
        ? `${HOSTS.binanceFutures}/fapi/v1/klines?symbol=${symbol}&interval=${interval}&limit=${limit}`
        : `${HOSTS.binanceSpot}/api/v3/klines?symbol=${symbol}&interval=${interval}&limit=${limit}`;
    const data = await fetchJson(url);
    if (!Array.isArray(data) || !data.length) throw new Error(JSON.stringify(data).slice(0, 200));
    return {
      source: `Binance ${market}`,
      candles: data.map((k) => ({ t: +k[0], o: +k[1], h: +k[2], l: +k[3], c: +k[4], v: +k[5] })),
    };
  } catch (e) {
    errs.push(`Binance: ${e.message}`);
  }
  try {
    const bi = BYBIT_INTERVAL[interval];
    if (!bi) throw new Error(`interval ${interval} not supported on Bybit fallback`);
    const category = market === "futures" ? "linear" : "spot";
    const data = await fetchJson(`${HOSTS.bybit}/v5/market/kline?category=${category}&symbol=${symbol}&interval=${bi}&limit=${limit}`);
    const list = data?.result?.list;
    if (!Array.isArray(list) || !list.length) throw new Error(JSON.stringify(data).slice(0, 200));
    return {
      source: `Bybit ${category} (Binance fallback)`,
      candles: list.slice().reverse().map((k) => ({ t: +k[0], o: +k[1], h: +k[2], l: +k[3], c: +k[4], v: +k[5] })),
    };
  } catch (e) {
    errs.push(`Bybit: ${e.message}`);
  }
  throw new Error(`${symbol} ${interval}: ${errs.join(" | ")}`);
}

// ---- websocket KLINE store: candles (incl. the forming one) stay live over the websocket, REST is only the one-time seed.
// EMA / RSI / ATR / MACD ... are all computed from these OHLC candles by the TA engine, so they update live without any REST call.
// Env: KLINE_WS=0 (off) | KLINE_PREWARM_TOP=20 (keep top-N movers warm) | KLINE_PREWARM_INTERVALS=15m,1h | KLINE_PREWARM_MIN_VOL=10000000
//      KLINE_WS_MAX_STREAMS=150 | KLINE_IDLE_MIN=30 | KLINE_FRESH_SEC=120 | BINANCE_WS_KLINE_FUTURES_URL / BINANCE_WS_KLINE_SPOT_URL
const KWS_ENABLED = WS_ENABLED && process.env.KLINE_WS !== "0";
const KWS_URLS = {
  futures: process.env.BINANCE_WS_KLINE_FUTURES_URL || "wss://fstream.binance.com/market/ws",
  spot: process.env.BINANCE_WS_KLINE_SPOT_URL || "wss://data-stream.binance.vision/ws",
};
const KWS_MAX_STREAMS = Math.max(10, Math.floor(Number(process.env.KLINE_WS_MAX_STREAMS || 150)));   // Binance allows more, stay well under
const KWS_IDLE_MS = Math.max(1, Number(process.env.KLINE_IDLE_MIN || 30)) * 60e3;
const KWS_FRESH_MS = Math.max(15, Number(process.env.KLINE_FRESH_SEC || 120)) * 1000;
const KWS_SEED_MIN = 300, KWS_KEEP = 1000, KWS_SEED_GAP_MS = 250;
const klineStore = new Map();   // "market:SYMBOL:interval" -> entry
const mkK = () => ({ ws: null, status: "idle", err: null, reconnects: 0, backoff: 1000, started: false, lastMsg: 0, openedAt: 0, subs: new Set(), mid: 0 });
const kws = { futures: mkK(), spot: mkK() };
let kSeedChain = Promise.resolve();
let kNonBinanceUntil = 0;
const kStream = (sym, iv) => `${sym.toLowerCase()}@kline_${iv}`;

function kSend(market, method, streams) {
  const st = kws[market];
  if (st.status !== "open" || !streams.length) return;
  try { for (let i = 0; i < streams.length; i += 40) st.ws.send(JSON.stringify({ method, params: streams.slice(i, i + 40), id: ++st.mid })); } catch { /* reconnect will resubscribe */ }
}
function kSub(market, sym, iv) { const n = kStream(sym, iv); kws[market].subs.add(n); kSend(market, "SUBSCRIBE", [n]); }
function kUnsub(market, sym, iv) { const n = kStream(sym, iv); kws[market].subs.delete(n); kSend(market, "UNSUBSCRIBE", [n]); }

function kApply(e, c) {
  const last = lastOf(e.candles);
  if (!last) { e.candles.push(c); return; }
  if (c.t === last.t) e.candles[e.candles.length - 1] = c;
  else if (c.t > last.t) {
    if (c.t - last.t > INTERVAL_MS[e.interval] * 1.5) e.stale = true;      // missed candles -> reseed on next request
    e.candles.push(c);
    if (e.candles.length > KWS_KEEP) e.candles.splice(0, e.candles.length - KWS_KEEP);
  }
}

async function startKlineWs(market) {
  const st = kws[market];
  if (!KWS_ENABLED || !st || st.started) return;
  st.started = true;
  const WS = await wsCtor();
  if (!WS) { st.status = "unavailable: this Node has no WebSocket (add the 'ws' package or use Node 22+)"; return; }
  const connect = () => {
    st.status = "connecting";
    let ws;
    const later = (why) => { st.status = "reconnecting"; st.err = why || st.err; st.reconnects++; setTimeout(connect, st.backoff); st.backoff = Math.min(st.backoff * 2, 30000); };
    try { ws = new WS(KWS_URLS[market]); } catch (e) { later(e.message); return; }
    st.ws = ws;
    ws.addEventListener("open", () => {
      st.status = "open"; st.openedAt = Date.now(); st.lastMsg = Date.now(); st.backoff = 1000; st.err = null;
      for (const e of klineStore.values()) if (e.market === market) e.stale = true;   // anything seeded before this connection may have gaps
      const all = [...st.subs];
      all.forEach((_, i) => { if (i % 40 === 0) setTimeout(() => kSend(market, "SUBSCRIBE", all.slice(i, i + 40)), (i / 40) * 250); });
    });
    ws.addEventListener("message", (ev) => {
      try {
        const m = JSON.parse(String(ev.data));
        const d = m.data || m;
        if (d.e !== "kline" || !d.k) return;
        st.lastMsg = Date.now();
        const k = d.k;
        const e = klineStore.get(`${market}:${d.s}:${k.i}`);
        if (!e) return;
        const c = { t: +k.t, o: +k.o, h: +k.h, l: +k.l, c: +k.c, v: +k.v };
        e.lastMsg = Date.now();
        if (!e.ready) { if (e.buf.length < 300) e.buf.push(c); return; }       // seed in progress: replay after the REST seed lands
        kApply(e, c);
      } catch { /* ignore bad frame */ }
    });
    let dead = false;
    const retry = (why) => { if (dead) return; dead = true; try { ws.close(); } catch { /* already closed */ } later(why || "closed"); };
    ws.addEventListener("close", () => retry("closed"));
    ws.addEventListener("error", (e) => retry(e?.message || "error"));
  };
  connect();
  setInterval(() => {
    if (st.status === "open" && st.subs.size && Date.now() - Math.max(st.lastMsg, st.openedAt) > 60000) {
      st.err = "no kline data for 60s - reconnecting";
      try { st.ws.close(); } catch { /* ignore */ }
    }
  }, 15000).unref?.();
}

// ---- bot-assisted seeding: the Termux bot (its own, changing mobile IP) fetches the history candles, so the server IP is never used for REST
// Flow: kSeed -> botKlines() queues a job -> bot long-polls GET /bot/kline-jobs -> bot fetches Binance klines -> POST /bot/kline-result -> promise resolves.
// If the bot is offline, slow, banned or sends junk, kSeed falls back to the server's own REST (then Bybit) exactly as before.
// Env: KLINE_VIA_BOT=0 (off) | KLINE_BOT_WAIT_SEC=30 (max wait for the bot before falling back)
const KBOT_ON = process.env.KLINE_VIA_BOT !== "0";
const KBOT_WAIT_MS = Math.max(5, Number(process.env.KLINE_BOT_WAIT_SEC || 30)) * 1000;
const kJobs = new Map();          // id -> { id, market, symbol, interval, limit, state, resolve, reject, timer }
const kJobWaiters = [];           // parked long-poll responses from the bot
let kBotS5At = 0;
let kJobSeq = 0, kBotSeenAt = 0, kBotPausedUntil = 0, kBotServed = 0, kBotFailed = 0;

function botKlineOk() {
  if (!KBOT_ON || !BOT_KEY || Date.now() < kBotPausedUntil) return false;
  return Date.now() - Math.max(kBotSeenAt, botStore.heartbeat?.at || 0) < 90e3;
}
const botS5Ok = () => botKlineOk() && Date.now() - kBotS5At < 90e3;   // only a new bot (polls with s5=1) gets S5 jobs
function kTakeJobs(s5, max = 40) {
  const out = [];
  for (const j of kJobs.values()) {
    if (j.state !== "pending" || (j.type === "s5" && !s5)) continue;
    j.state = "taken";
    out.push({ id: j.id, type: j.type, market: j.market, symbol: j.symbol, interval: j.interval, limit: j.limit });
    if (out.length >= max) break;
  }
  return out;
}
function kFlushWaiters() {
  for (const w of [...kJobWaiters]) {
    const jobs = kTakeJobs(w.s5);
    if (!jobs.length) continue;
    kJobWaiters.splice(kJobWaiters.indexOf(w), 1);
    clearTimeout(w.timer);
    w.res.json({ jobs });
  }
}
function botKlines(market, symbol, interval, limit) {
  return new Promise((resolve, reject) => {
    const id = `k${++kJobSeq}-${Date.now().toString(36)}`;
    const job = { id, market, symbol, interval, limit, state: "pending", resolve, reject, timer: null };
    job.timer = setTimeout(() => { kJobs.delete(id); kBotFailed++; reject(new Error(`bot did not answer within ${KBOT_WAIT_MS / 1000}s`)); }, KBOT_WAIT_MS);
    kJobs.set(id, job);
    kFlushWaiters();
  });
}
function botS5(market, symbol) {
  return new Promise((resolve, reject) => {
    const id = `s${++kJobSeq}-${Date.now().toString(36)}`;
    const job = { id, type: "s5", market, symbol, state: "pending", resolve, reject, timer: null };
    job.timer = setTimeout(() => { kJobs.delete(id); kBotFailed++; reject(new Error("bot did not answer S5 job in 40s")); }, 40000);
    kJobs.set(id, job);
    kFlushWaiters();
  });
}
function kValidS5(p) {
  const fresh = (t, ms) => Math.abs(Date.now() - +t) < ms;
  return !!p && Array.isArray(p.klines) && p.klines.length >= 101 && p.klines.every((k) => Array.isArray(k) && k.length >= 10 && Number.isFinite(+k[9]))
    && fresh(lastOf(p.klines)[0], 2 * INTERVAL_MS["5m"])
    && Array.isArray(p.snaps) && p.snaps.length === 3 && p.snaps.every((s) => s.bids?.length && s.asks?.length) && fresh(p.snaps[2].t, 120e3)
    && Array.isArray(p.trades) && p.trades.length > 0;
}
function kSanitizeRows(rows, job) {
  if (!Array.isArray(rows) || rows.length > 1000) return null;
  const ms = INTERVAL_MS[job.interval];
  const byT = new Map();
  for (const r of rows) {
    if (!Array.isArray(r) || r.length < 6) continue;
    const c = { t: +r[0], o: +r[1], h: +r[2], l: +r[3], c: +r[4], v: +r[5] };
    if (!Object.values(c).every(Number.isFinite) || c.t <= 0 || c.h < c.l) continue;
    byT.set(c.t, c);
  }
  const out = [...byT.values()].sort((a, b) => a.t - b.t);
  if (out.length < Math.min(30, job.limit)) return null;
  if (lastOf(out).t + 2 * ms < Date.now()) return null;          // stale data: not the current candle
  return out;
}
function botKlineJobsHandler(req, res) {
  if (!botAuth(req)) return res.status(401).json({ error: "bad or missing x-bot-key" });
  kBotSeenAt = Date.now();
  const s5 = req.query.s5 === "1";
  if (s5) kBotS5At = Date.now();
  const jobs = kTakeJobs(s5);
  const wait = Math.min(25, Math.max(0, Number(req.query.wait) || 0));
  if (jobs.length || !wait) return res.json({ jobs });
  const w = { res, timer: null, s5 };
  const drop = () => { clearTimeout(w.timer); const i = kJobWaiters.indexOf(w); if (i >= 0) kJobWaiters.splice(i, 1); };
  w.timer = setTimeout(() => { drop(); kBotSeenAt = Date.now(); if (s5) kBotS5At = Date.now(); res.json({ jobs: [] }); }, wait * 1000);
  res.on("close", drop);          // res (not req): in Node 16+ req "close" fires as soon as the request body is read
  kJobWaiters.push(w);
}
function botKlineResultHandler(req, res) {
  if (!botAuth(req)) return res.status(401).json({ error: "bad or missing x-bot-key" });
  kBotSeenAt = Date.now();
  const b = req.body || {};
  const job = kJobs.get(String(b.id || ""));
  if (!job) return res.json({ ok: false, late: true });
  kJobs.delete(job.id);
  clearTimeout(job.timer);
  if (b.error || (job.type === "s5" ? !b.s5 : !Array.isArray(b.rows))) {
    const ra = Number(b.retry_after_sec);
    if (Number.isFinite(ra) && ra > 0) kBotPausedUntil = Date.now() + Math.min(ra * 1000, 3 * 3600e3);
    else if (/418|429|ban|too many/i.test(String(b.error))) kBotPausedUntil = Date.now() + 10 * 60e3;
    kBotFailed++;
    job.reject(new Error(`bot: ${String(b.error || "no rows").slice(0, 160)}`));
    return res.json({ ok: true });
  }
  if (job.type === "s5") {
    if (!kValidS5(b.s5)) { kBotFailed++; job.reject(new Error("bot sent unusable/stale S5 data")); return res.json({ ok: false }); }
    kBotServed++;
    job.resolve(b.s5);
    return res.json({ ok: true });
  }
  const candles = kSanitizeRows(b.rows, job);
  if (!candles) { kBotFailed++; job.reject(new Error("bot sent unusable candles")); return res.json({ ok: false, error: "unusable candles" }); }
  kBotServed++;
  job.resolve({ source: `Binance ${job.market} (via bot)`, candles });
  res.json({ ok: true });
}

function klinesBanned(market) {          // every route has the klines endpoint paused (418/429 ban memory)
  const path = market === "futures" ? "/fapi/v1/klines" : "/api/v3/klines";
  const now = Date.now();
  return BIN_ROUTES.every((r) => (routeState.get(`${r.name}:${path}`)?.until || 0) > now);
}
function klineFresh(e, limit) {
  return e.ready && !e.stale && kws[e.market].status === "open" && Date.now() - e.lastMsg < KWS_FRESH_MS && (e.candles.length >= limit || e.exhausted);
}
function klineOut(e, limit) {
  return { source: `Binance ${e.market} (websocket)`, candles: e.candles.slice(-limit).map((c) => ({ t: c.t, o: c.o, h: c.h, l: c.l, c: c.c, v: c.v })) };
}
function kDrop(e) { klineStore.delete(`${e.market}:${e.symbol}:${e.interval}`); kUnsub(e.market, e.symbol, e.interval); }

async function kSeed(e, limit) {
  const want = Math.min(KWS_KEEP, Math.max(limit, KWS_SEED_MIN));
  kSeedChain = kSeedChain.then(() => new Promise((r) => setTimeout(r, KWS_SEED_GAP_MS)));   // spread seeds so a burst can never trigger a ban
  await kSeedChain;
  let r = null;
  if (botKlineOk()) {
    try { r = await botKlines(e.market, e.symbol, e.interval, want); }
    catch (err) { recordErr("botKlines", `${e.symbol} ${e.interval}`, err.message); }
  }
  if (!r) r = await getKlinesRest(e.symbol, e.interval, want, e.market);
  if (!String(r.source).startsWith("Binance")) {
    // Binance REST is banned/down and Bybit answered: never mix Bybit candles with Binance websocket updates
    kNonBinanceUntil = Date.now() + 5 * 60e3;
    kDrop(e);
    return { rest: r };
  }
  e.candles = r.candles.slice();
  e.exhausted = r.candles.length < want;
  e.stale = false;
  e.lastMsg = Date.now();
  const buf = e.buf; e.buf = []; e.ready = true;
  buf.forEach((c) => kApply(e, c));       // websocket updates that arrived while the seed was loading
  return { e };
}

async function getKlines(symbol, interval, limit, market) {
  if (!KWS_ENABLED || !INTERVAL_MS[interval] || (market !== "futures" && market !== "spot")) return getKlinesRest(symbol, interval, limit, market);
  startKlineWs(market).catch(() => {});
  const key = `${market}:${symbol}:${interval}`;
  let e = klineStore.get(key);
  if (e?.seeding) { await e.seeding.catch(() => {}); e = klineStore.get(key); }
  if (e && klineFresh(e, limit)) { e.lastUse = Date.now(); return klineOut(e, limit); }
  if (kws[market].status !== "open" || (!e && klinesBanned(market) && !botKlineOk())) return getKlinesRest(symbol, interval, limit, market);   // ws not ready / Binance REST banned: old behaviour (Bybit fallback)
  if (!e) {
    if ([...klineStore.values()].filter((x) => x.market === market).length >= KWS_MAX_STREAMS) {
      const old = [...klineStore.values()].filter((x) => x.market === market && !x.seeding).sort((a, b) => a.lastUse - b.lastUse)[0];
      if (old) kDrop(old); else return getKlinesRest(symbol, interval, limit, market);
    }
    e = { market, symbol, interval, candles: [], buf: [], ready: false, stale: false, exhausted: false, lastMsg: 0, lastUse: Date.now(), seeding: null };
    klineStore.set(key, e);
    kSub(market, symbol, interval);          // subscribe BEFORE the REST seed so no candle can fall into a gap
  } else { e.ready = false; e.buf = []; }
  e.lastUse = Date.now();
  const entry = e;
  entry.seeding = kSeed(entry, limit);
  let res;
  try { res = await entry.seeding; }
  catch (err) { kDrop(entry); throw err; }
  finally { entry.seeding = null; }
  if (res.rest) return { source: res.rest.source, candles: res.rest.candles.slice(-limit) };
  return klineOut(entry, limit);
}

setInterval(() => {                         // drop streams nobody asked for in a while
  const now = Date.now();
  for (const e of [...klineStore.values()]) if (!e.seeding && now - e.lastUse > KWS_IDLE_MS) kDrop(e);
}, 120000).unref?.();

function startKlinePrewarm() {              // optional: keep the top-N movers' candles live so scans/analysis never touch REST
  const topN = Math.floor(Number(process.env.KLINE_PREWARM_TOP || 0));
  if (!KWS_ENABLED || topN <= 0) return;
  const ivs = String(process.env.KLINE_PREWARM_INTERVALS || "15m,1h").split(",").map((x) => x.trim()).filter((x) => INTERVAL_MS[x]);
  const minVol = Number(process.env.KLINE_PREWARM_MIN_VOL || 10e6);
  let busy = false;
  const tick = async () => {
    if (busy || (Date.now() < kNonBinanceUntil && !botKlineOk()) || (klinesBanned("futures") && !botKlineOk())) return;
    const snap = wsSnapshot("futures");
    if (!snap) return;
    busy = true;
    try {
      const top = snap.filter((t) => /USDT$/.test(t.symbol) && t.quoteVol >= minVol && Number.isFinite(t.pct)).sort((a, b) => Math.abs(b.pct) - Math.abs(a.pct)).slice(0, topN);
      for (const t of top) for (const iv of ivs) { try { await getKlines(t.symbol, iv, KWS_SEED_MIN, "futures"); } catch { /* next tick retries */ } }
    } finally { busy = false; }
  };
  setTimeout(tick, 5000);
  setInterval(tick, 60000).unref?.();
}

function buildKlineWsStatus() {
  return {
    enabled: KWS_ENABLED,
    markets: Object.fromEntries(Object.entries(kws).map(([m, st]) => [m, {
      status: st.status, streams: st.subs.size, entries: [...klineStore.values()].filter((e) => e.market === m).length,
      last_message_sec_ago: st.lastMsg ? Math.round((Date.now() - st.lastMsg) / 1000) : null, reconnects: st.reconnects, error: st.err,
    }])),
    prewarm_top: Math.floor(Number(process.env.KLINE_PREWARM_TOP || 0)),
    bot_seed: { enabled: KBOT_ON && !!BOT_KEY, bot_recent: botKlineOk(), pending_jobs: kJobs.size, served: kBotServed, failed: kBotFailed, paused_min: Math.max(0, Math.ceil((kBotPausedUntil - Date.now()) / 60000)) },
  };
}

function toCsv(candles, intervalMs) {
  const forming = lastOf(candles).t + intervalMs > Date.now();
  const rows = candles.map((c, k) => `${fmt(c.t)},${c.o},${c.h},${c.l},${c.c},${c.v}${forming && k === candles.length - 1 ? ",FORMING" : ""}`);
  return `time_utc,open,high,low,close,volume,flag\n${rows.join("\n")}`;
}

// ---------- CHART PATTERN PLAYBOOK (reference only) ----------
// From the user's cheat-sheet screenshots (continuation / reversal patterns + pullback types).
// It is a MEMORY AID for Claude, Gemini and DeepSeek: which pattern is it, usual direction, usual entry / SL / measured target.
// It is NOT proof. Every analyst must still compute its own entry, SL (ATR + structure) and targets, check volume, R:R and the
// precaution rules, and may reject a pattern. Turn the prompt injection off with env CHART_PATTERN_PROMPT=off.
const CHART_PATTERN_PLAYBOOK = [
  { key: "ascending triangle", match: ["ascending triangle"], kind: "continuation (bullish)", dir: "long",
    entry: "close above the flat resistance (or breakout + retest of it)", sl: "below the last higher low / rising trendline",
    target: "triangle height (widest part) added to the breakout level", watch: "breakout candle should have rising volume; a close back inside = failed breakout" },
  { key: "descending triangle", match: ["descending triangle"], kind: "continuation (bearish)", dir: "short",
    entry: "close below the flat support (or breakdown + retest from below)", sl: "above the last lower high / falling trendline",
    target: "triangle height projected down from the breakdown level", watch: "breakdown needs volume; reclaiming the support = failed breakdown" },
  { key: "symmetrical triangle", match: ["symmetrical triangle"], kind: "continuation either way (neutral until it breaks)", dir: "breakout side",
    entry: "close beyond EITHER trendline, usually in the direction of the prior trend", sl: "other side of the triangle / last swing inside it",
    target: "triangle height projected from the breakout", watch: "no trade while price is still inside; false breaks are common near the apex" },
  { key: "bull flag / pennant", match: ["bull flag"], kind: "continuation (bullish)", dir: "long",
    entry: "close above the upper line of the flag / pennant after a strong pole", sl: "below the flag / pennant low",
    target: "pole height added to the breakout (measured move)", watch: "volume should shrink inside the flag and expand on the break; deep flags (>50% of pole) are weak" },
  { key: "bear flag / pennant", match: ["bear flag"], kind: "continuation (bearish)", dir: "short",
    entry: "close below the lower line of the flag / pennant after a strong down pole", sl: "above the flag / pennant high",
    target: "pole height projected down from the breakdown", watch: "volume shrinks inside, expands on the break" },
  { key: "bullish pennant", match: ["bullish pennant"], kind: "continuation (bullish)", dir: "long",
    entry: "close above the small converging triangle after a sharp up pole", sl: "below the pennant low", target: "pole height from the breakout", watch: "same as bull flag, but the consolidation is a small triangle" },
  { key: "bearish pennant", match: ["bearish pennant"], kind: "continuation (bearish)", dir: "short",
    entry: "close below the small converging triangle after a sharp down pole", sl: "above the pennant high", target: "pole height down from the breakdown", watch: "same as bear flag, but the consolidation is a small triangle" },
  { key: "bullish rectangle", match: ["rectangle"], kind: "continuation inside a range (direction = prior trend)", dir: "long if trend up, short if trend down",
    entry: "close beyond the range edge in the trend direction (bullish: above the top; bearish: below the bottom)", sl: "other side of the rectangle / just inside the range",
    target: "rectangle height projected from the breakout", watch: "a rectangle without a prior trend is just a range: fade edges only if the range is clean, otherwise wait" },
  { key: "falling wedge", match: ["falling wedge", "bullish wedge"], kind: "reversal (bullish) - or continuation when it forms as a pullback in an uptrend", dir: "long",
    entry: "close above the upper (falling) line", sl: "below the last wedge low", target: "start of the wedge (its widest height) or the previous swing high", watch: "declining volume into the apex, expansion on the break" },
  { key: "rising wedge", match: ["rising wedge", "bearish wedge"], kind: "reversal (bearish) - or continuation when it forms as a bounce in a downtrend", dir: "short",
    entry: "close below the lower (rising) line", sl: "above the last wedge high", target: "start of the wedge (its widest height) or the previous swing low", watch: "momentum divergence inside the wedge makes it stronger" },
  { key: "head & shoulders", match: ["head & shoulders", "head and shoulders"], kind: "reversal (bearish)", dir: "short",
    entry: "close below the neckline (or the neckline retest from below)", sl: "above the right shoulder (conservative: above the head)",
    target: "head-to-neckline height projected down from the neckline", watch: "right shoulder on lower volume; no trade before the neckline breaks" },
  { key: "inverse head & shoulders", match: ["inverse head & shoulders", "inverse head and shoulders", "inverse head"], kind: "reversal (bullish)", dir: "long",
    entry: "close above the neckline (or retest of it from above)", sl: "below the right shoulder (conservative: below the head)",
    target: "head-to-neckline height projected up from the neckline", watch: "breakout needs volume" },
  { key: "double top", match: ["double top"], kind: "reversal (bearish)", dir: "short",
    entry: "close below the neckline (the low between the two tops)", sl: "above the second top", target: "top-to-neckline height projected down", watch: "second top on weaker volume / divergence is a plus" },
  { key: "double bottom", match: ["double bottom"], kind: "reversal (bullish)", dir: "long",
    entry: "close above the neckline (the high between the two bottoms)", sl: "below the second bottom", target: "neckline-to-bottom height projected up", watch: "second bottom with a sweep / hammer on volume is a plus" },
  { key: "triple top", match: ["triple top"], kind: "reversal (bearish)", dir: "short",
    entry: "close below the support under the three tops", sl: "above the highest top", target: "top-to-support height projected down", watch: "three equal highs = buy-side liquidity; wait for the close below" },
  { key: "triple bottom", match: ["triple bottom"], kind: "reversal (bullish)", dir: "long",
    entry: "close above the resistance over the three bottoms", sl: "below the lowest bottom", target: "resistance-to-bottom height projected up", watch: "three equal lows = sell-side liquidity; wait for the close above" },
  { key: "channel", match: ["ascending channel", "descending channel"], kind: "trend channel (not on the cheat sheet)", dir: "with the channel",
    entry: "pullback to the channel edge with a reversal candle, or a close beyond the edge for a breakout", sl: "beyond the touched edge by about 1 ATR", target: "opposite edge of the channel", watch: "a break against the channel flips the bias" },
  { key: "broadening", match: ["broadening"], kind: "unstable / neutral (not on the cheat sheet)", dir: "none",
    entry: "usually skip; only trade a clear close beyond the last swing", sl: "wide", target: "n/a", watch: "wide whipsaw candles - precaution rules about spikes apply" },
];
const PULLBACK_TYPES = [
  { name: "Simple pullback", desc: "price breaks a level, comes back once to retest the broken S/R and bounces (one touch). Entry on the rejection candle at the retest, SL beyond the retest wick." },
  { name: "Complex pullback", desc: "price dips back through the level (sweeps it) or makes a messy W / M around it, then reclaims it. Wait for the reclaim close; SL beyond the sweep low/high." },
  { name: "Perfect pullback", desc: "clean staircase: break, retest of the old resistance as new support (or the reverse for shorts), bounce, break again, retest again. Highest quality; enter on the retest rejection with volume." },
];
const CHART_PATTERN_DISCLAIMER = "REFERENCE ONLY, NOT PROOF. Use it to recognise the shape, then do your OWN calculation: entry from structure, SL from ATR + S/R (not just the pattern edge), targets from measured move AND the nearest real S/R / liquidity, R:R >= 1.4 from the worst entry. Require a CLOSED candle beyond the line, volume confirmation, and no conflict with the precaution rules. Say clearly if the pattern is weak, late, failed or not actually there.";

function playbookFor(patternName) {
  const n = String(patternName || "").toLowerCase();
  let best = null, bestLen = 0;   // longest matching keyword wins ("inverse head" must beat "head & shoulders")
  for (const e of CHART_PATTERN_PLAYBOOK) for (const m of e.match) if (n.includes(m) && m.length > bestLen) { best = e; bestLen = m.length; }
  return best;
}
function playbookForDetected(chartPatterns) {
  const seen = new Set();
  const out = [];
  for (const cp of chartPatterns || []) {
    const e = playbookFor(cp.pattern);
    if (!e || seen.has(e.key)) continue;
    seen.add(e.key);
    out.push({ detected: `${cp.pattern} [${cp.status}]`, type: e.kind, usual_direction: e.dir, usual_entry: e.entry, usual_sl: e.sl, usual_target: e.target, watch_for: e.watch });
  }
  return out;
}
function chartPatternPromptText() {
  const lines = CHART_PATTERN_PLAYBOOK.map((e) => `- ${e.key.toUpperCase()} [${e.kind}; usual direction: ${e.dir}] entry: ${e.entry}; SL: ${e.sl}; target: ${e.target}; watch: ${e.watch}`);
  const pb = PULLBACK_TYPES.map((p) => `- ${p.name}: ${p.desc}`);
  return `CHART PATTERN REMINDER (cheat sheet; ${CHART_PATTERN_DISCLAIMER})\nWhile analysing, check whether any of these shapes is forming in the candles and name it with its status (forming / confirmed / failed):\n${lines.join("\n")}\nPullback types after a breakout:\n${pb.join("\n")}`;
}

// ---------- STRATEGY PLAYBOOK (reference only) ----------
// From the user's TradingView guide: 20 official built-in strategies + 5 popular community setups.
// Memory aid for Claude, Gemini and DeepSeek: which strategy fits which market regime. NOT proof and NOT a signal generator.
// The analysts may also invent their OWN strategy (see STRATEGY_BUILD_RULES). Turn the prompt injection off with env STRATEGY_PROMPT=off.
const STRATEGY_PLAYBOOK = [
  { key: "BarUpDn", cat: "price action", how: "long on a green candle opening above the previous close, short on a red candle opening below it", fits: "intraday momentum swings", avoid: "choppy range, dead volume" },
  { key: "Bollinger Bands", cat: "mean reversion", how: "buy when price closes below the lower band and comes back inside, sell when it closes above the upper band and comes back inside", fits: "sideways / ranging market", avoid: "strong trend (price walks the band)" },
  { key: "Bollinger Bands Directed", cat: "mean reversion", how: "same as Bollinger but only longs OR only shorts, aligned with the higher-timeframe trend", fits: "pullbacks inside a trend", avoid: "when the higher timeframe is unclear" },
  { key: "Channel BreakOut", cat: "breakout", how: "buy above the highest high of the last N bars, sell below the lowest low of N bars", fits: "trending breakouts after compression", avoid: "range with false breaks, low volume" },
  { key: "Consecutive Up/Down", cat: "momentum", how: "buy after X consecutive green candles, sell after Y consecutive red candles", fits: "strong directional runs", avoid: "exhaustion after a spike (RSI extreme)" },
  { key: "Greedy", cat: "gap / momentum", how: "follow gap-up / gap-down opens and scale in on fills", fits: "index / stock session opens", avoid: "24h crypto (no real gaps) - mostly not applicable" },
  { key: "InSide Bar", cat: "price action", how: "candle range inside the mother candle; trade the breakout of the mother high/low in the trend direction", fits: "compression before expansion", avoid: "inside bar in the middle of a range" },
  { key: "Keltner Channels", cat: "volatility / trend", how: "long when price crosses the upper Keltner band (EMA + ATR), short when it crosses the lower band", fits: "volatility expansion trends", avoid: "range, squeeze that has not broken yet" },
  { key: "MACD", cat: "trend / momentum", how: "buy when MACD crosses above signal, sell when it crosses below", fits: "swing trends", avoid: "sideways (many whipsaw crosses)" },
  { key: "Momentum", cat: "momentum", how: "close minus close N bars ago; long when momentum rises above zero, short below zero", fits: "clean trends", avoid: "range / transition" },
  { key: "OutSide Bar", cat: "price action", how: "candle high above previous high AND low below previous low; enter in the close direction", fits: "reversal / expansion points at key levels", avoid: "outside bar with no level behind it" },
  { key: "Parabolic SAR", cat: "trend following", how: "buy when the SAR dots flip below price, sell when above; SAR is the trailing stop", fits: "strong one-sided trend (ADX high)", avoid: "range (constant flips)" },
  { key: "Pivot Extension", cat: "pivot / swing", how: "identify pivot highs/lows (left/right bars) and enter on breakouts of them in the trend direction", fits: "trend continuation", avoid: "no clear swing structure" },
  { key: "Pivot Reversal", cat: "reversal", how: "buy-stop above a confirmed pivot high, sell-stop below a confirmed pivot low", fits: "structure breaks at support/resistance", avoid: "mid-range pivots" },
  { key: "Price Channel", cat: "breakout", how: "Donchian-style channel: buy on the upper-band breakout, sell on the lower-band breakdown", fits: "positional trend following (1H/4H/1D)", avoid: "low timeframes in noise" },
  { key: "RSI", cat: "oscillator", how: "buy when RSI crosses back up through 30, sell when it crosses back down through 70", fits: "ranges and with-trend pullback entries", avoid: "strong trend (RSI stays overbought/oversold)" },
  { key: "Stochastic Slow", cat: "oscillator", how: "%K crosses above %D below 20 = buy; crosses below %D above 80 = sell", fits: "short-term swing reversals in a range", avoid: "strong trend" },
  { key: "Supertrend", cat: "trend / ATR", how: "buy on a green flip, sell on a red flip of the ATR Supertrend line", fits: "crypto trending markets (very popular)", avoid: "sideways (flip-flops)" },
  { key: "Technical Ratings", cat: "multi-indicator", how: "combined MA + oscillator rating; long on Strong Buy, short on Strong Sell", fits: "cross-check only, not a standalone trigger", avoid: "using it alone" },
  { key: "Volty Expan Close", cat: "volatility breakout", how: "stop-entry orders at close +/- a multiple of ATR for the next bar", fits: "sudden volatility spikes / range expansion", avoid: "after the spike already happened (late)" },
  { key: "UT Bot", cat: "ATR trailing (community)", how: "buy when price closes above the ATR trailing-stop line, sell when below (tune key value + ATR period)", fits: "5m-1H trend moves", avoid: "tight range" },
  { key: "EMA Ribbon 8/21/55", cat: "trend alignment (community)", how: "fast EMAs stacked above the slow EMA and a bounce after a pullback = long (mirror for short)", fits: "1H/4H trending crypto", avoid: "EMAs tangled = no trend" },
  { key: "ORB", cat: "intraday session (community)", how: "mark the first 15-30 min high/low, trade the breakout with a VWAP filter and a fixed R:R", fits: "session markets (stocks/indices); on crypto use a session open like 00:00 UTC", avoid: "narrow, low-volume opens" },
  { key: "SMC FVG + BOS", cat: "market structure (community)", how: "after a Break of Structure, enter on the pullback into the fair value gap, SL behind the swing low/high", fits: "structure-driven trends and reversals", avoid: "BOS without displacement / no unfilled FVG" },
  { key: "Chandelier Exit", cat: "volatility exit (community)", how: "trailing stop N x ATR below the highest high (above the lowest low for shorts)", fits: "trailing an existing trade on 4H/1D", avoid: "as an entry signal" },
];
const STRATEGY_BACKTEST_WARNING = "Backtest caution (from the guide): include fees/slippage (0.05-0.1% per side), beware repainting / Heikin-Ashi / higher-timeframe look-ahead that fakes a high win rate. Here: use closed candles only and test the exact plan with the Time Machine before it goes to the bot.";
const STRATEGY_BUILD_RULES = `YOU MAY ALSO BUILD YOUR OWN STRATEGY. If none of the listed ones fits (or a combination fits better), design one from the data and state it explicitly: NAME; the REGIME it fits (trending / ranging / squeeze / reversal); TRIGGER (a condition on CLOSED candles); ENTRY zone; SL (ATR + structure); TP1 / TP2; INVALIDATION; and why it suits THIS coin right now. Prefer 2-3 independent confirmations (e.g. regime + structure + volume/candle) instead of stacking many correlated indicators. No look-ahead or repainting. A custom strategy must pass the same checks as any other: R:R >= 1.4 from the worst entry, precaution rules, Time Machine before sending. Match the strategy to the regime and never force one: if nothing fits, the answer is NO TRADE. Always say which strategy (built-in or custom) the plan uses and put its name in the plan notes.`;

// ---------- USER STRATEGIES (from the user's two PDFs) ----------
// STRATEGY_MODE=mine (default): trades are searched ONLY with these. STRATEGY_MODE=all restores the old generic playbook.
const MY_STRATEGY_ON = !/^(all|off)$/i.test(String(process.env.STRATEGY_MODE ?? "mine").trim());
const MY_STRATEGIES = `USER STRATEGIES (mandatory): find and judge trades ONLY with S1, S2, S3, S4, S5, S6 or S7. Name the one used and show each condition as PASS/FAIL. If any required condition fails or its data is missing, answer NO TRADE and say what to wait for. Use closed candles only.

S1 - 15m LIQUIDITY SWEEP + 1m SNIPER (target RR 1:3 to 1:5+, minimum 1:3)
Long: (1) price above the 15m EMA200; (2) 15m sweep of a previous swing low with a strong close back inside the range; (3) mark the bullish order block (last red candle) or FVG at the origin of the up impulse that broke structure; (4) price returns to that zone, then a 1m CHoCH/BOS with a strong green candle; (5) enter on the small 1m pullback/FVG after that BOS. Short: mirror (below EMA200, swing high swept, bearish OB = last green candle or bearish FVG, 1m bearish CHoCH/BOS, pullback entry).
SL: just beyond the 1m confirmation swing. TP: nearest opposite 15m swing / liquidity pool. Move SL to breakeven only after 1:2. Book 50-70% at 1:3 and trail the rest to the 15m swing target. If the 1m pullback is missed, do not chase.

S2 - 5m EMA SQUEEZE + TRAIL (target RR 1:4 to 1:6, trending days)
EMA20/50/200 squeezed tight and price in a narrow box; enter at the close of a strong full-body candle breaking the box in the EMA200 direction. SL: opposite box edge or 1.5 x ATR(14) from entry. Exit: hold until a full candle closes on the other side of EMA20 (no fixed target).

S3 - LEARNER GAUTAM 1-MINUTE (HTF = 1D)
Mark levels on the DAILY chart first: previous day high/low (PDH/PDL), major daily swing highs/lows, daily supply/demand zones. Act only when price taps or enters one of them; never enter on the touch alone.
Triggers on 1m: resistance rejection short (bearish candle / shooting star, next candle breaks its low); support bounce long (bullish candle / hammer, next candle breaks its high); failed shooting star long (close above its high); failed hammer short (red candle breaks its low).
SL: just beyond the trigger candle / local swing (failed pattern: beyond its extreme). TP: nearest opposing 1m/5m swing (failed patterns: next liquidity). RR at least 1.5R to 2R. No trading in mid-range chop. Never average down or widen the stop.

S4 - 5m LIQUIDITY SWEEP + MSS + RETRACE (bias = 1H, execution = 5m, minimum RR 1:2)
1H bullish: only buys. 1H bearish: only sells. Unclear: no trade. Levels: PDH/PDL, Asian session high/low, recent swing highs/lows, liquidity pools.
Long: (1) wick takes PDL or a swing low and the body closes back above it; (2) a strong bullish displacement candle breaks a minor swing high (MSS); (3) mark the order block / FVG of the MSS move; (4) price retraces into it; (5) bullish rejection candle = entry. Short: mirror with PDH / swing high.
A body that closes and holds beyond the level with follow-through is a real breakout, not a sweep: no S4 trade.
SL: beyond the sweep wick plus 1.0-1.5 x ATR(14) buffer. TP1: nearest minor swing / liquidity pool, book 50%. TP2: trail to the next major liquidity level. Trade ONLY inside kill zones, New York time: London 02:00-05:00, New York 08:30-11:30.

S5 - BUY/SELL VOLUME + ORDER FLOW LEVEL BREAK (5m, minimum RR 1:2; also a confirmation for S1-S4, S6, S7)
Break long at resistance (mirror for short at support): (1) S5 score at least 4/6; (2) a closed 5m candle beyond the level; (3) entry on that close or the retest; (4) no S5 red flags (wall unknown / pulled / refilling, absorption); always show red_flags to the user first. SL: back inside the level by 1 x ATR(14). Targets: next swing level, book walls, ATR projection (estimates). For S1-S4, S6 and S7, report S5 as CONFIRMS / CONTRADICTS / UNAVAILABLE; if it contradicts, say so and prefer waiting. For rejection or sweep trades, a weak break score supports the reversal.

S6 - HILEGA MILEGA (15m; RSI14, 3 EMA of RSI, 21 WMA of RSI)
Long: (1) RSI above 50; (2) 3 EMA below RSI; (3) 21 WMA has just crossed above 50. Short: mirror (RSI below 50, 3 EMA above RSI, WMA just crossed below 50). The source gives entry only; assumed: SL at the 10-candle swing (at least 0.3%), target 2R. Use the s6_hilega values.

S7 - EMA 21 SCALP (5m, target 1:1.5)
Long: (1) a candle crosses and closes above EMA21; (2) a red candle within the next 3 candles; (3) no close back below EMA21; (4) entry above the red candle high. SL: below that candle low or the recent swing low (at least 0.3%). Short: mirror. Use the ema21 values.

RISK AND SESSIONS: risk 0.5-1% of capital per trade (never above 1%); stop for the day after 3 straight stop-losses (2-3 for S3). Preferred crypto windows IST: 12:30-15:30 and 18:30-22:30; avoid low-liquidity weekend hours.

PRIORITY over the general precautions: for S1-S7 the strategy's own trend filter, entry timeframe, stop placement, targets and risk size replace the general rules on 1h-only analysis, EMA20/VWAP/DI/MACD alignment, minimum ATR stop distance, 1h ATR target limits and 2% position size. The BTC filter, stale-data, Time Machine and skip rules still apply. State fees as a fraction of R, because 1m stops are tight.`;

// =====================================================================
// S5 - BUY/SELL VOLUME + ORDER FLOW LEVEL BREAK CHECK
// Candle estimate = user's Pine "BS" formula. Real aggressive volume = Binance taker buy volume (market orders).
// Limit orders = order book (3 snapshots), market orders = aggTrades. A heuristic, NOT a probability or guarantee.
// =====================================================================
const s5Pct = (buy, sell) => (buy + sell > 0 ? ((buy - sell) / (buy + sell)) * 100 : 0);
const s5Sum = (a, f) => a.reduce((s, x) => s + f(x), 0);

function s5Candle(k) {
  const h = +k[2], l = +k[3], c = +k[4], v = +k[5], tb = +k[9], range = h - l;
  return {
    t: +k[0], o: +k[1], h, l, c, v,
    estBuy: range ? (v * (c - l)) / range : 0,      // Pine buyVolume
    estSell: range ? (v * (h - c)) / range : 0,     // Pine sellVolume
    mktBuy: tb, mktSell: v - tb,                    // real taker (market order) volume
  };
}

// Past check: every earlier swing high/low, its next touch, and whether it broke, split by buy/sell delta on the touch candle.
function s5History(cs, A, dir) {
  const k = 3, tol = 0.15 * A, up = dir === 1;
  const stat = () => ({ broke: 0, rejected: 0 });
  const out = { delta_supported: stat(), delta_not_supported: stat() };
  const used = new Set();
  for (let i = k; i < cs.length - k; i++) {
    const key = up ? "h" : "l", level = cs[i][key];
    if (!cs.slice(i - k, i + k + 1).every((x) => (up ? level >= x.h : level <= x.l))) continue;
    for (let j = i + k + 1; j < cs.length; j++) {
      const c = cs[j];
      if ((up ? c.h : -c.l) < dir * level - tol) continue;          // not touched yet
      if (used.has(j) || dir * (c.c - level) > tol) break;          // already counted, or closed beyond on the touch itself
      used.add(j);
      const g = dir * s5Pct(c.mktBuy, c.mktSell) > 10 ? out.delta_supported : out.delta_not_supported;
      for (let n = j + 1; n < Math.min(cs.length, j + 13); n++) {
        if (dir * (cs[n].c - level) > tol) { g.broke++; break; }
        if (dir * (level - cs[n].c) > A) { g.rejected++; break; }
      }
      break;
    }
  }
  for (const g of Object.values(out)) {
    const n = g.broke + g.rejected;
    g.samples = n;
    g.break_rate_pct = n >= 10 ? Math.round((g.broke / n) * 100) : "too few samples";
  }
  return out;
}

async function s5Data(sym, market = "spot", level, side = "resistance") {
  const fut = market === "futures";
  const base = fut ? `${HOSTS.binanceFutures}/fapi/v1` : `${HOSTS.binanceSpot}/api/v3`;
  const live = (path) => binanceRequest(`${base}/${path}`, { dataKey: true });
  const dir = side === "support" ? -1 : 1;

  let pack = null;   // data fetched by the phone bot (its IP), server REST only as fallback
  if (botS5Ok()) {
    try { pack = await botS5(market, sym); }
    catch (err) { recordErr("botS5", sym, err.message); }
  }
  const rows = pack ? pack.klines : await fetchJson(`${base}/klines?symbol=${sym}&interval=5m&limit=1000`);
  const all = rows.map(s5Candle);
  const cs = all.filter((c) => c.t + INTERVAL_MS["5m"] <= Date.now());
  if (cs.length < 100) throw new Error("not enough 5m candles for S5");
  const A = mean(cs.slice(-14).map((c, i) => {
    const p = cs[cs.length - 15 + i].c;
    return Math.max(c.h - c.l, Math.abs(c.h - p), Math.abs(c.l - p));
  }));
  const price = lastOf(all).c;

  const swingPrices = cs.filter((c, i) => i >= 3 && i < cs.length - 3 &&
    cs.slice(i - 3, i + 4).every((x) => (dir === 1 ? c.h >= x.h : c.l <= x.l))).map((c) => (dir === 1 ? c.h : c.l));
  const beyond = (from) => swingPrices.filter((p) => dir * (p - from) > 0).sort((a, b) => dir * (a - b));
  const lv = level ?? beyond(price)[0] ?? (dir === 1 ? Math.max(...cs.slice(-288).map((c) => c.h)) : Math.min(...cs.slice(-288).map((c) => c.l)));
  const tol = 0.15 * A;

  // --- limit orders: 3 book snapshots, then market orders over the same window ---
  const snaps = [];
  let t0 = Date.now();
  for (let i = 0; !pack && i < 3; i++) {
    if (i) await new Promise((r) => setTimeout(r, 4000));
    const d = await live(`depth?symbol=${sym}&limit=1000`);
    snaps.push({ bids: d.bids.map(([p, q]) => [+p, +q]), asks: d.asks.map(([p, q]) => [+p, +q]) });
  }
  let t1 = Date.now();
  if (pack) {
    for (const d of pack.snaps) snaps.push({ bids: d.bids.map(([p, q]) => [+p, +q]), asks: d.asks.map(([p, q]) => [+p, +q]) });
    t0 = +pack.snaps[0].t; t1 = +pack.snaps[2].t;
  }
  const trades = (pack ? pack.trades : await live(`aggTrades?symbol=${sym}&limit=1000`)).map((x) => ({ p: +x.p, q: +x.q, t: +x.T, buy: !x.m }));
  const mktBuy = s5Sum(trades, (x) => (x.buy ? x.q : 0)), mktSell = s5Sum(trades, (x) => (x.buy ? 0 : x.q));

  const book = lastOf(snaps);
  const wallSide = (s) => (dir === 1 ? s.asks : s.bids);
  const wallQty = (s) => s5Sum(wallSide(s).filter(([p]) => Math.abs(p - lv) <= tol), ([, q]) => q);
  const edge = lastOf(wallSide(book))?.[0];
  const covered = edge !== undefined && dir * (edge - (lv + dir * tol)) >= 0 && dir * (lv - price) > -tol;
  let wall = { status: "unknown (level is outside the visible order book or already behind price)" };
  if (covered) {
    const first = wallQty(snaps[0]), last = wallQty(book), drop = first - last;
    const eaten = s5Sum(trades.filter((x) => x.t >= t0 && x.t <= t1 && x.buy === (dir === 1) && Math.abs(x.p - lv) <= tol), (x) => x.q);
    let status = "stable";
    if (first > 0 && drop > 0.15 * first) status = eaten >= 0.5 * drop ? "being eaten by market orders" : "cancelled / pulled (possible spoof)";
    else if (first > 0 && eaten > 0.15 * first) status = "refilling (hidden / iceberg seller or buyer)";
    else if (drop < -0.15 * first) status = "growing";
    wall = { status, qty_first: sig(first), qty_last: sig(last), market_volume_into_wall: sig(eaten) };
  }

  const near = (arr) => s5Sum(arr.filter(([p]) => Math.abs(p - price) <= price * 0.005), ([, q]) => q);
  const bidNear = mean(snaps.map((s) => near(s.bids))), askNear = mean(snaps.map((s) => near(s.asks)));
  const bidAskRatio = askNear ? bidNear / askNear : null;

  const win = (n) => {
    const x = cs.slice(-n);
    return {
      pine_buy: sig(s5Sum(x, (c) => c.estBuy)), pine_sell: sig(s5Sum(x, (c) => c.estSell)),
      market_buy: sig(s5Sum(x, (c) => c.mktBuy)), market_sell: sig(s5Sum(x, (c) => c.mktSell)),
      delta_pct: sig(s5Pct(s5Sum(x, (c) => c.mktBuy), s5Sum(x, (c) => c.mktSell)), 3),
    };
  };
  const volume = { last_3_candles: win(3), last_12_candles: win(12), last_48_candles: win(48) };
  const relVol = mean(cs.slice(-3).map((c) => c.v)) / (mean(cs.slice(-51, -3).map((c) => c.v)) || 1);
  const flowPct = s5Pct(mktBuy, mktSell);
  const moved = dir * (lastOf(trades)?.p - trades[0]?.p);
  const absorbed = dir * flowPct > 20 && moved <= 0;
  const closedBeyond = dir * (lastOf(cs).c - lv) > 0;

  const checks = {
    candle_delta_in_break_direction: dir * volume.last_3_candles.delta_pct > 10,
    live_market_orders_in_break_direction: dir * flowPct > 10,
    order_book_supports: bidAskRatio !== null && (dir === 1 ? bidAskRatio >= 1.2 : bidAskRatio <= 1 / 1.2),
    wall_weakening_by_execution: wall.status.startsWith("being eaten"),
    relative_volume_1_2x: relVol >= 1.2,
    no_absorption: !absorbed,
  };
  // Red flags cap the score at 3/6. A level already crossed by a closed candle has no wall left to read, so that is not a flag.
  const crossed = closedBeyond && dir * (price - lv) > 0 && !covered;
  if (crossed) wall = { status: "not applicable (level already crossed by a closed candle)" };
  const redFlags = [
    wall.status.startsWith("unknown") && "WALL UNKNOWN: level not covered by the visible order book",
    wall.status.startsWith("cancelled") && "WALL PULLED: possible spoofing",
    wall.status.startsWith("refilling") && "WALL REFILLING: possible hidden / iceberg orders",
    absorbed && "ABSORPTION: market orders are not moving price",
  ].filter(Boolean);
  const passed = Object.values(checks).filter(Boolean).length;
  const score = redFlags.length ? Math.min(passed, 3) : passed;
  const verdict = closedBeyond && score >= 4 ? "BREAK CONFIRMED by closed candle + flow"
    : closedBeyond ? "closed beyond the level but flow is weak: fake-break risk, wait for retest"
    : score >= 4 ? "pressure favours a break: WAIT for a 5m close beyond the level"
    : score <= 2 ? "weak pressure: rejection more likely than break" : "mixed: NO TRADE";

  // --- how far: next swing levels, biggest limit walls beyond the level, ATR multiples ---
  const walls = wallSide(book).filter(([p]) => dir * (p - lv) > tol).sort((a, b) => b[1] - a[1]).slice(0, 3)
    .map(([p, q]) => ({ price: p, qty: q }));

  const summary = {
    data_source: pack ? "Binance via bot" : "Binance direct (server)",
    symbol: sym, market, side, level: sig(lv, 8), level_source: level === undefined ? "auto (nearest 5m swing)" : "user",
    price, atr14_5m: sig(A), red_flags: redFlags, score: `${score}/6`, checks_passed: passed, checks, verdict,
    volume_5m: volume, relative_volume: sig(relVol, 3),
    live_market_orders: { seconds_covered: trades.length ? Math.round((lastOf(trades).t - trades[0].t) / 1000) : 0, buy: sig(mktBuy), sell: sig(mktSell), delta_pct: sig(flowPct, 3), absorption: absorbed },
    limit_orders: { bid_qty_within_0_5pct: sig(bidNear), ask_qty_within_0_5pct: sig(askNear), bid_ask_ratio: sig(bidAskRatio, 3), wall_at_level: wall },
    targets_estimate: {
      next_swing_levels: beyond(lv).reduce((o, p) => (o.length < 3 && Math.abs(p - (o.length ? lastOf(o) : lv)) > 0.5 * A ? [...o, p] : o), []),
      largest_book_walls_beyond: walls,
      atr_projection: [sig(lv + dir * A, 8), sig(lv + dir * 2 * A, 8)],
    },
    past_check_same_direction: s5History(cs, A, dir),
    warning: "Order book can change in seconds and hidden orders are invisible. Score is not a probability.",
  };
  const csv = all.slice(-40).map((c) => [fmt(c.t), c.c, sig(c.estBuy), sig(c.estSell), sig(c.mktBuy), sig(c.mktSell)].join(",")).join("\n");
  return `S5 BUY/SELL VOLUME + ORDER FLOW\n${JSON.stringify(summary)}\n\n5m BUY/SELL (last row may be forming)\ntime_utc,close,pine_buy,pine_sell,market_buy,market_sell\n${csv}`;
}
const s5DataSafe = async (...args) => {
  try { return await s5Data(...args); }
  catch (e) { return `S5 DATA UNAVAILABLE (${e.message}). Do not claim any S5 confirmation.`; }
};

// Multi-timeframe data the three strategies need (1D levels, 15m, 5m, 1m)
async function myStrategyData(sym, market = "spot") {
  const now = Date.now();
  const load = async (iv, n) => {
    const { candles } = await getKlines(sym, iv, n, market);
    return { all: candles, closed: candles.filter((c) => c.t + INTERVAL_MS[iv] <= now) };
  };
  const [d, h1, m15, m5, m1] = await Promise.all([load("1d", 200), load("1h", 300), load("15m", 500), load("5m", 500), load("1m", 300)]);
  const [s5up, s5down] = [await s5DataSafe(sym, market, undefined, "resistance"), await s5DataSafe(sym, market, undefined, "support")];
  const emaLast = (cs, n) => {
    if (cs.length < n) return null;
    let e = mean(cs.slice(0, n).map((c) => c.c));
    for (let i = n; i < cs.length; i++) e += (cs[i].c - e) * (2 / (n + 1));
    return sig(e);
  };
  const swings = (cs, key, k = 3) => {
    const better = key === "h" ? (a, b) => a >= b : (a, b) => a <= b;
    return cs.filter((c, i) => i >= k && i < cs.length - k && cs.slice(i - k, i + k + 1).every((x) => better(c[key], x[key])))
      .slice(-6).map((c) => ({ price: c[key], date: fmt(c.t).slice(0, 10) }));
  };
  const brief = (x, iv) => {
    const a = analyzeCandles(x.all, INTERVAL_MS[iv]);
    return {
      ema20: emaLast(x.closed, 20), ema50: emaLast(x.closed, 50), ema200: emaLast(x.closed, 200), atr14: a.volatility.atr14,
      last_close: lastOf(x.closed)?.c, recent_sweeps: a.liquidity.recent_sweeps_last10,
      buy_side_pools: a.liquidity.buy_side_pools_above, sell_side_pools: a.liquidity.sell_side_pools_below,
      structure_events: a.market_structure.recent_events.slice(0, 4), fair_value_gaps: a.fair_value_gaps,
    };
  };
  const prev = lastOf(d.closed);
  const ist = new Date(now + 330 * 60000);
  const mins = ist.getUTCHours() * 60 + ist.getUTCMinutes();
  const ny = Object.fromEntries(new Intl.DateTimeFormat("en-US", { timeZone: "America/New_York", hourCycle: "h23", hour: "2-digit", minute: "2-digit" }).formatToParts(new Date(now)).map((x) => [x.type, x.value]));
  const nyMin = Number(ny.hour) * 60 + Number(ny.minute);
  const dayStart = Math.floor(now / 86400000) * 86400000;
  const asia = m15.closed.filter((c) => c.t >= dayStart && c.t < dayStart + 8 * 3600000);   // Asian session taken as 00:00-08:00 UTC
  const summary = {
    s4_kill_zone_now: nyMin >= 120 && nyMin < 300 ? "London" : nyMin >= 510 && nyMin < 690 ? "New York" : "none",
    new_york_time: `${ny.hour}:${ny.minute}`,
    asian_session: asia.length ? { high: Math.max(...asia.map((c) => c.h)), low: Math.min(...asia.map((c) => c.l)), complete: now >= dayStart + 8 * 3600000 } : null,
    symbol: sym, market, current_price: lastOf(m1.all)?.c, time_ist: fmt(now + 330 * 60000),
    in_preferred_session: (mins >= 750 && mins <= 930) || (mins >= 1110 && mins <= 1350),
    weekend: [0, 6].includes(ist.getUTCDay()),
    htf_1d: { pdh: prev?.h, pdl: prev?.l, swing_highs: swings(d.closed, "h"), swing_lows: swings(d.closed, "l") },
    h1: brief(h1, "1h"), m15: brief(m15, "15m"), m5: brief(m5, "5m"), m1: brief(m1, "1m"),
    s6_hilega: { "15m": hilega(m15.closed), "5m": hilega(m5.closed) },
    ema21: { "15m": ema21(m15.closed), "5m": ema21(m5.closed) },
  };
  const csv = (x, iv, n) => `${iv} CANDLES (oldest -> newest, UTC)\n${toCsv(x.all.slice(-n), INTERVAL_MS[iv])}`;
  return `MULTI-TIMEFRAME STRATEGY DATA (computed by code; mark daily supply/demand zones from the 1d candles)\n${JSON.stringify(summary)}\n\n${csv(d, "1d", 60)}\n\n${csv(h1, "1h", 80)}\n\n${csv(m15, "15m", 100)}\n\n${csv(m5, "5m", 80)}\n\n${csv(m1, "1m", 120)}\n\n${s5up}\n\n${s5down}`;
}
// S6 / S7 values from closed candles (candle shape: { c })
function ema21(cs) {
  let e = cs[0]?.c;
  for (const x of cs) e += (x.c - e) / 11;
  return e;
}
function hilega(cs) {
  let g = 0, l = 0, ema = null;
  const r = [];
  for (let i = 1; i < cs.length; i++) {
    const d = cs[i].c - cs[i - 1].c, n = Math.min(i, 14);
    g += (Math.max(d, 0) - g) / n;
    l += (Math.max(-d, 0) - l) / n;
    if (i >= 14) r.push(l === 0 ? 100 : 100 - 100 / (1 + g / l));
  }
  if (r.length < 22) return null;
  for (const x of r) ema = ema === null ? x : ema + (x - ema) / 2;
  const wma = (a) => a.reduce((s, x, i) => s + x * (i + 1), 0) / 231;
  return { rsi: r.at(-1), ema3: ema, wma21: wma(r.slice(-21)), wma21_prev: wma(r.slice(-22, -1)) };
}
const myStrategyDataSafe = async (sym, market) => {
  try { return await myStrategyData(sym, market); }
  catch (e) { return `MULTI-TIMEFRAME STRATEGY DATA UNAVAILABLE (${e.message}). Answer NO TRADE for any strategy whose timeframe is missing.`; }
};

function strategyPromptText() {
  if (MY_STRATEGY_ON) return MY_STRATEGIES;
  const lines = STRATEGY_PLAYBOOK.map((e) => `- ${e.key} [${e.cat}]: ${e.how}. Fits: ${e.fits}. Avoid: ${e.avoid}.`);
  return `STRATEGY REMINDER (TradingView guide; reference only, not signals). First decide the market regime, then pick the strategy that fits it:\n${lines.join("\n")}\n${STRATEGY_BACKTEST_WARNING}\n${STRATEGY_BUILD_RULES}`;
}
// Which strategies fit the CURRENT analysis (computed from the server's own numbers; a hint, not a decision)
function suggestStrategies(a) {
  try {
    const verdict = String(a?.sideways?.verdict || "");
    const adx = a?.indicators?.adx?.value ?? 0;
    const rsi = a?.indicators?.rsi14 ?? 50;
    const pb = a?.indicators?.bollinger?.percent_b;
    const squeeze = !!a?.volatility?.squeeze;
    const relVol = a?.volume?.rel_volume_last ?? 1;
    const st = a?.extra_indicators?.supertrend_10_3?.direction || "";
    const trending = /TRENDING/i.test(verdict) && adx >= 25;
    const sideways = /SIDEWAYS/i.test(verdict) || adx < 20;
    const regime = trending ? "trending" : sideways ? "sideways / ranging" : "transition / mixed";
    const favoured = [], avoid = [];
    const fav = (k, why) => favoured.push({ strategy: k, why });
    const avd = (k, why) => avoid.push({ strategy: k, why });
    if (trending) {
      fav("Supertrend", `trend regime, ADX ${adx}, supertrend ${st || "n/a"}`);
      fav("EMA Ribbon 8/21/55", "enter the pullback in the trend direction, not the extension");
      fav("MACD", "momentum crosses aligned with the trend");
      if (adx >= 30) { fav("Parabolic SAR", `strong trend (ADX ${adx})`); fav("Chandelier Exit", "use to trail an open trade"); }
      avd("Bollinger Bands / RSI / Stochastic Slow (counter-trend)", "mean reversion fights a trending market; only take them as with-trend pullbacks");
    } else if (sideways) {
      fav("Bollinger Bands (Directed)", "range regime: fade the band edges");
      fav("RSI", "range regime: 30/70 re-entries");
      fav("Stochastic Slow", "range regime: crosses at 20/80");
      avd("Supertrend / MACD / Parabolic SAR / Momentum", "trend followers whipsaw in a range");
      avd("Channel BreakOut / Price Channel", "false breakouts are common unless the squeeze below is true");
    } else {
      fav("Pivot Reversal / SMC FVG + BOS", "transition: wait for a structure break + pullback");
      avd("any strategy without a fresh structure break", "regime unclear: skipping is valid");
    }
    if (squeeze) { fav("Channel BreakOut / Price Channel / Keltner Channels / Volty Expan Close", "Bollinger squeeze: volatility expansion may follow (wait for the closed-candle break + volume)"); }
    const cp = (a?.candlestick_patterns || []).filter((x) => x.candles_ago <= 1).map((x) => x.pattern);
    if (cp.some((x) => /inside bar/i.test(x))) fav("InSide Bar", "inside bar just printed: trade the mother-candle break with volume");
    if (cp.some((x) => /engulfing|outside/i.test(x))) fav("OutSide Bar", "engulfing / outside bar just printed: needs a key level behind it");
    if (rsi >= 70 || rsi <= 30) avd("chasing the move (Consecutive Up/Down, Momentum)", `RSI ${rsi} is extreme: wait for a pullback or a confirmed reversal`);
    if (relVol >= 1.5 && trending && rsi < 70 && rsi > 30) fav("Consecutive Up/Down / Momentum", `volume ${relVol}x average supports continuation`);
    const ms = a?.market_structure?.recent_events || [];
    if (ms.some((e) => e.candles_ago <= 10) && (a?.fair_value_gaps || []).length) fav("SMC FVG + BOS", "a BOS/CHoCH printed in the last 10 candles and unfilled FVGs exist");
    return { regime, favoured, avoid_now: avoid, note: "Hint from the server's numbers. Pick or invent the strategy yourself, test it with the Time Machine, and skip if nothing fits." };
  } catch (e) {
    return { regime: "unknown", favoured: [], avoid_now: [], note: `strategy hint failed: ${e.message}` };
  }
}

// ---------- INDICATOR PLAYBOOK (reference only) ----------
// From the user's two TradingView indicator PDFs: the master usage list + the 110+ built-in directory.
// Memory aid for Claude, Gemini and DeepSeek. The server itself computes EMA20/50/200, RSI, MACD, ADX, Bollinger, ATR, Supertrend,
// StochRSI, session VWAP, volume profile, Fibonacci and RSI divergence. Anything else must be computed from the raw candles
// and labelled approximate: never invent a number. Turn the prompt injection off with env INDICATOR_PROMPT=off.
const INDICATOR_USAGE_LIST = `
trend|EMA|9/21 EMA for short-term trend and dynamic support/resistance; 50/200 EMA for the major trend and Golden/Death Cross.
trend|SMA|Institutional levels (50 / 200 SMA); price above = bullish bias, below = bearish bias.
trend|Supertrend|Green line under price = uptrend (use as trailing SL); red line above price = downtrend.
trend|Ichimoku Cloud|Price above the cloud (Kumo) = strong uptrend, below = downtrend, inside the cloud = sideways / no-trade zone.
trend|Parabolic SAR|Dots under candles = bullish, above = bearish; best as a trailing stop in a running trend.
trend|Linear Regression (candle / channel)|Filters noise, shows a smooth trend direction and upper/lower statistical deviation bands.
momentum|RSI|70+ overbought, 30- oversold; use divergence and the 50 level as trend support/resistance confirmation.
momentum|MACD|MACD crossing above signal = bullish momentum; histogram rising above zero = trend strength growing.
momentum|Stochastic / Stochastic RSI|Fast oscillator for range-bound markets: %K/%D crosses time swing reversals and pullback entries.
momentum|ADX|Gives trend STRENGTH, not direction: ADX < 20 weak / sideways, ADX > 25 strong trend.
momentum|CCI|Above +100 = breakout strength, below -100 = breakdown momentum; zero-line cross can time pullback entries.
momentum|Awesome Oscillator|Zero-line cross, Twin Peaks and Saucer setups show momentum shifts and trend continuation.
volume|VWAP|Key intraday benchmark: price above = buyers in control, below = sellers in control.
volume|Anchored VWAP|Anchor to a major swing high/low or news candle to see the institutional average entry and S/R.
volume|Volume Profile (VPVR / fixed range)|POC (highest-volume price), VAH and VAL mark high-probability support/resistance zones.
volume|OBV|Spots accumulation/distribution before a breakout and price-vs-volume divergence.
volume|CMF / MFI|CMF > 0 sustained = accumulation; MFI is a volume-weighted RSI (buying vs selling pressure).
volatility_sr|Bollinger Bands|Tight bands (squeeze) = a bigger breakout is coming; wide bands = mean-reversion or band-walk trades.
volatility_sr|ATR|Not an entry signal: use it for SL distance (1.5x or 2x ATR) and position sizing.
volatility_sr|Keltner Channels|Combine with Bollinger for TTM Squeeze setups and smooth channel breakouts.
volatility_sr|Pivot Points|Auto R1-R3 / S1-S3 from the previous day/week HLC; good intraday targets.
volatility_sr|Auto Fib Retracement|Swing-to-swing 0.382 / 0.5 / 0.618 (golden zone) pullback entry zones.
community|UT Bot Alerts|ATR trailing signal with Buy/Sell labels; tune Key Value and ATR period (intraday, Renko/Heikin Ashi).
community|Smart Money Concepts (LuxAlgo)|Auto BOS, CHoCH, Order Blocks and Fair Value Gaps.
community|Squeeze Momentum (LazyBear)|Bollinger-inside-Keltner squeeze; histogram shows the likely explosion direction.
community|WaveTrend Oscillator (LazyBear)|Fast reversal dots in overbought/oversold zones; popular in crypto and forex.
community|Sessions / Killzones|Asian, London and New York high/low boxes to trade session liquidity sweeps and breakouts.
`;
const INDICATOR_DIRECTORY = `
moving_averages_trend|SMA|Average price over N bars for baseline trend direction.
moving_averages_trend|EMA|Weights recent candles more heavily for faster trend signals.
moving_averages_trend|WMA|Linearly weights recent closes to cut lag.
moving_averages_trend|DEMA|Smooths price faster than a standard EMA.
moving_averages_trend|TEMA|Further reduces lag on fast-moving charts.
moving_averages_trend|HMA (Hull)|Smooth, low-lag curve for spotting early trend turns.
moving_averages_trend|ALMA|Gaussian-filtered average to reduce false spikes.
moving_averages_trend|SMMA|Slow, steady average for long-term support/resistance.
moving_averages_trend|VWMA|Gives higher weight to high-volume bars.
moving_averages_trend|LSMA|Plots the linear-regression endpoint as a trend line.
moving_averages_trend|McGinley Dynamic|Auto-adjusts speed to market volatility.
moving_averages_trend|Adaptive & Hamming MAs|Adjust smoothing based on noise or window weights.
moving_averages_trend|MA Cross / EMA Cross|Marks fast-over-slow moving average crossovers.
moving_averages_trend|MA with EMA Cross|Combines simple and exponential crossover signals.
moving_averages_trend|Multiple MA & Guppy MMA|Stacks short and long averages to show trend alignment.
moving_averages_trend|Moving Average Channel|Plots upper and lower MA bands around price.
moving_averages_trend|SuperTrend|ATR-based trailing line that flips green/red on trend shifts.
moving_averages_trend|Ichimoku Cloud|Five-line system showing trend, momentum and cloud S/R.
moving_averages_trend|Parabolic SAR|Trailing dots above or below candles for stop placement.
moving_averages_trend|Williams Alligator|Three smoothed MAs (Jaw, Teeth, Lips) for trend phases.
moving_averages_trend|Aroon|Bars since highest high / lowest low (0-100).
moving_averages_trend|ADX & Directional Movement|Trend strength (+DI, -DI, ADX) without direction.
moving_averages_trend|Trend Strength Index|Quantifies consistency of directional price movement.
moving_averages_trend|Linear Regression Curve/Slope|Best-fit trend line and its angle of change.
momentum_oscillators|RSI|0-100 gauge, overbought > 70 and oversold < 30.
momentum_oscillators|Connors RSI|Combines RSI, streak length and percentile rank for short swings.
momentum_oscillators|Stochastic|Compares close to the high-low range (%K and %D).
momentum_oscillators|Stochastic RSI|Applies the Stochastic formula to RSI for faster turns.
momentum_oscillators|MACD|Difference between fast and slow EMAs plus signal histogram.
momentum_oscillators|Awesome Oscillator|Histogram of 5-period vs 34-period median price SMAs.
momentum_oscillators|Accelerator Oscillator|Speed of change in the Awesome Oscillator.
momentum_oscillators|Momentum (MOM)|Net price change over N bars.
momentum_oscillators|Rate Of Change (ROC)|Percentage price change over N periods.
momentum_oscillators|CCI|Price deviation from the statistical mean.
momentum_oscillators|Williams %R|Momentum oscillator scaled 0 to -100.
momentum_oscillators|Ultimate Oscillator|Blends short, medium and long timeframes to cut false signals.
momentum_oscillators|TRIX|Triple-smoothed EMA rate of change to filter minor noise.
momentum_oscillators|True Strength Index (TSI)|Double-smoothed momentum oscillator around zero.
momentum_oscillators|SMI Ergodic|Signal-line momentum tool based on TSI.
momentum_oscillators|Chande Momentum Oscillator|Up-day vs down-day momentum (-100 to +100).
momentum_oscillators|Know Sure Thing (KST)|Weighted sum of four smoothed ROC timeframes.
momentum_oscillators|Coppock Curve|Long-term momentum curve used for major bottom reversals.
momentum_oscillators|Fisher Transform|Converts prices to a Gaussian distribution for sharp turns.
momentum_oscillators|Relative Vigor Index (RVI)|Compares closing gain to total candle range.
momentum_oscillators|Detrended Price Oscillator|Removes the long-term trend to isolate short cycles.
momentum_oscillators|Price Oscillator (PPO)|Percentage difference between two moving averages.
momentum_oscillators|Balance of Power|Buyer vs seller strength within each bar.
momentum_oscillators|Accumulative Swing Index|Cumulative score of open, high, low, close swings.
momentum_oscillators|Rank Correlation Index|Spearman rank correlation of price order over time.
momentum_oscillators|Majority Rule|Percentage of recent bars closing higher than the previous bar.
volume_money_flow|Volume|Standard bar-by-bar traded volume.
volume_money_flow|VWAP|Intraday volume-weighted average price benchmark.
volume_money_flow|Volume Profile (Visible Range)|Traded volume at each price level on screen.
volume_money_flow|Volume Profile (Fixed Range)|Volume histogram across a user-selected span.
volume_money_flow|Session Volume Profile|Per-session POC, Value Area High and Value Area Low.
volume_money_flow|OBV|Running total adding volume on up bars, subtracting on down bars.
volume_money_flow|Accumulation/Distribution|Cumulative money flow using the close location.
volume_money_flow|CMF|20-period buying/selling pressure between -1 and +1.
volume_money_flow|Chaikin Oscillator|MACD applied to the Accumulation/Distribution line.
volume_money_flow|MFI|Volume-weighted RSI measuring inflow/outflow (0-100).
volume_money_flow|Klinger Oscillator|Compares volume force with price trend direction.
volume_money_flow|Elder's Force Index|Price change times volume to gauge move power.
volume_money_flow|Ease of Movement|Relates price change to volume to show low-resistance moves.
volume_money_flow|Price Volume Trend (PVT)|Cumulative volume adjusted by percentage price change.
volume_money_flow|Volume Oscillator|Percentage spread between fast and slow volume MAs.
volume_money_flow|Net Volume|Up-bar volume minus down-bar volume.
volatility_channels|Bollinger Bands|Middle SMA with upper/lower standard-deviation bands.
volatility_channels|Bollinger %B|Where price sits relative to the upper/lower band.
volatility_channels|Bollinger Bands Width|Band expansion and low-volatility squeezes.
volatility_channels|ATR|Average bar range in price units for stop sizing.
volatility_channels|Keltner Channels|EMA centerline with ATR-based envelopes.
volatility_channels|Donchian Channels|Highest high and lowest low bands over N bars.
volatility_channels|Price Channel|Breakout channel tracking N-period highs and lows.
volatility_channels|Envelopes|Fixed percentage bands above and below an MA.
volatility_channels|Standard Error & SE Bands|Regression line with statistical error channels.
volatility_channels|Standard Deviation|Dispersion of closing prices from their mean.
volatility_channels|Chande Kroll Stop|ATR-based trailing stop lines for long and short exits.
volatility_channels|Choppiness Index|0-100: above 61.8 = sideways chop, below 38.2 = trend.
volatility_channels|Chop Zone|Color-coded bar indicator for trend vs consolidation.
volatility_channels|Mass Index|Detects range bulges to warn of upcoming reversals.
volatility_channels|Chaikin Volatility|Rate of change in the high-low spread.
volatility_channels|Relative Volatility Index|RSI calculation using standard deviation instead of price.
volatility_channels|Historical / Close / OHLC Volatility|Annualized statistical volatility metrics.
price_action_structure|Pivot Points Standard|Auto-plots daily/weekly/monthly S1-S3 and R1-R3.
price_action_structure|52 Week High/Low|Rolling one-year highest and lowest levels (stocks; of limited use on new crypto perps).
price_action_structure|Zig Zag|Filters minor noise to connect major swing highs and lows.
price_action_structure|Williams Fractal|5-bar local swing top and bottom arrows.
price_action_structure|Vortex Indicator|VI+ and VI- lines identifying new trend starts.
price_action_structure|Advance/Decline|Market breadth ratio (stock-market tool, not applicable to a single coin).
price_action_structure|Correlation Coefficient & Log|How closely two symbols move (-1 to +1), e.g. altcoin vs BTC.
price_action_structure|Spread & Ratio|Price difference or ratio between two instruments.
price_action_structure|Average / Median / Typical Price|Single-line OHLC midpoint calculations.
price_action_structure|Volatility Index|Implied market volatility benchmarks (VIX-type, not per coin).
`;
const parseIndLines = (txt) => txt.trim().split("\n").map((l) => { const [cat, name, ...rest] = l.split("|"); return { cat, name, use: rest.join("|") }; });
const INDICATOR_USAGE = parseIndLines(INDICATOR_USAGE_LIST);
const INDICATOR_DIR = parseIndLines(INDICATOR_DIRECTORY);
const INDICATOR_GOLDEN_RULE = "Indicator hygiene (from the guide): use at most 3 indicators for a decision, never two from the same category (e.g. RSI + Stochastic together is redundant). Best set: 1 trend (EMA / VWAP) + 1 momentum (RSI / MACD) + 1 volatility or S/R (ATR / Pivot). Volume is the confirmation, not another vote. Indicators confirm structure and price action; they do not replace them.";
const INDICATOR_COMPUTE_RULE = "If an indicator is not in the server data, compute it from the raw candles and label it approximate; if you cannot, say so. Never invent a value.";

function indicatorPromptText() {
  const usage = INDICATOR_USAGE.map((e) => `- [${e.cat}] ${e.name}: ${e.use}`).join("\n");
  const cats = {};
  for (const e of INDICATOR_DIR) (cats[e.cat] = cats[e.cat] || []).push(e.name);
  const dir = Object.entries(cats).map(([c, v]) => `- ${c}: ${v.join(", ")}`).join("\n");
  return `INDICATOR REMINDER (TradingView guide; reference only). How to read the main ones:\n${usage}\nOther built-in indicators you may use (names only; ask for the guide if you need the meaning):\n${dir}\n${INDICATOR_GOLDEN_RULE}\n${INDICATOR_COMPUTE_RULE}`;
}
// Quick vote per indicator category from the server's own numbers (a hint, not a decision)
function indicatorConfluence(a) {
  try {
    const ema = String(a?.indicators?.ema_alignment || a?.trend?.ema_alignment || "");
    const st = String(a?.extra_indicators?.supertrend_10_3?.direction || "");
    const vw = String(a?.extra_indicators?.session_vwap?.price_vs_vwap || "");
    const rsi = a?.indicators?.rsi14;
    const hist = a?.indicators?.macd?.hist;
    const adx = a?.indicators?.adx?.value;
    const rel = a?.volume?.rel_volume_last;
    const vote = (b) => (b > 0 ? "bullish" : b < 0 ? "bearish" : "neutral");
    let t = 0;
    if (/bullish/i.test(ema)) t++; else if (/bearish/i.test(ema)) t--;
    if (/up/i.test(st)) t++; else if (/down/i.test(st)) t--;
    if (vw === "above") t++; else if (vw === "below") t--;
    let m = 0;
    if (typeof rsi === "number") m += rsi > 55 ? 1 : rsi < 45 ? -1 : 0;
    if (typeof hist === "number") m += hist > 0 ? 1 : hist < 0 ? -1 : 0;
    const flags = [];
    if (typeof rsi === "number" && rsi >= 70) flags.push(`RSI ${rsi} overbought (do not chase)`);
    if (typeof rsi === "number" && rsi <= 30) flags.push(`RSI ${rsi} oversold (do not short the low)`);
    if (typeof adx === "number") flags.push(adx >= 25 ? `ADX ${adx}: strong trend` : adx < 20 ? `ADX ${adx}: weak / sideways` : `ADX ${adx}: building`);
    if (typeof rel === "number") flags.push(rel >= 1.2 ? `volume ${rel}x avg: confirms` : rel < 0.5 ? `volume ${rel}x avg: dead, no confirmation` : `volume ${rel}x avg: average`);
    if (a?.volatility?.squeeze) flags.push("Bollinger squeeze: expansion pending");
    const tv = vote(t), mv = vote(m);
    return {
      trend_vote: tv, momentum_vote: mv,
      trend_and_momentum_agree: tv !== "neutral" && tv === mv,
      flags,
      note: "Hint from the server's numbers (EMA stack, Supertrend, VWAP, RSI, MACD hist, ADX, rel. volume). " + INDICATOR_GOLDEN_RULE,
    };
  } catch (e) {
    return { note: `confluence hint failed: ${e.message}` };
  }
}

// ---------- PRECAUTION RULES injected into EVERY Gemini / DeepSeek prompt ----------
// Post-mortem of the TRUMP / LTC / TRX plan (2026-12-16). Turn off with env PRECAUTIONS_PROMPT=off.
const PRECAUTION_RULES = [
  "Never plan from brief scan data alone; a full 1h analysis per coin is required. If you only have scan data, say so and downgrade confidence.",
  "Long only if price > EMA20 and > session VWAP, +DI clearly above -DI (gap >= 5), no bearish MACD cross in the last 3 candles, structure HH+HL (not expanding HH+LL).",
  "Skip or wait for confirmation if the last 3 candles show bearish divergence, evening star, bearish engulfing/marubozu, or a buy-side sweep with bearish rejection.",
  "SL distance >= 1.5 x ATR(14), and >= 2 x ATR when ATR percentile > 90; the SL must sit beyond structure (support cluster / liquidity pool / supertrend), not inside noise.",
  "Show every TP distance as an ATR multiple using the REAL ATR value (never estimate). Intraday 1h: TP1 <= ~3 ATR and at/before the nearest resistance or liquidity pool; TP2 <= ~5 ATR.",
  "No chasing: skip if RSI > 70, 24h move > 30%, or right after a sweep rejection. Pullback limit entries need an expiry (cancel after 6 candles or if price runs > 1.5 ATR away) and an alternative breakout trigger. On pullbacks volume should dry up, then expand on the support re-test.",
  "Recompute R:R from the entry MID and show the arithmetic; another AI's numbers will be re-verified.",
  "A coin cannot be in both the pick list and the avoid list. Reject relative volume < 0.3.",
  "Position size = (account x 2%) / (entry - SL), capped at available capital (spot, no leverage); total open risk <= 4%; never open all setups at once.",
  "Data older than ~30 minutes, or price moved > 0.5 ATR since the analysis, must be refetched before entry.",
  "Do not enter any long if BTC/USDT is breaking below a 1h key support or below its own EMA20, whatever the altcoin looks like.",
  "Every plan must state an invalidation condition and a review time (+12h / +24h).",
  // --- loss post-mortem (1000PEPE long / EDEN short, 2026-12-17) ---
  "Shorts mirror longs: short only if price < EMA20 and < session VWAP, -DI clearly above +DI, no bullish MACD cross in the last 3 candles, structure LH+LL. Skip a fresh short when RSI < 30 unless price just retested a broken level and was rejected.",
  "Stop placement: never put the SL on, or just behind, a support/resistance level with >= 3 touches or an equal-highs/lows pool. Put it >= 0.75 ATR beyond the outermost wick of that cluster and reduce the position size to keep the 2% risk. A stop 'just beyond a level' is a stop-hunt target.",
  "Regime: in a SIDEWAYS (strong) market (score >= 5/6, ADX < 20) only fade the range edges; no mid-range 'pullback continuation' entries. A pullback with price on the wrong side of BOTH EMA20 and EMA50 (and no fresh CHoCH) is a flag against the trade, not a pullback.",
  "After a >= 3x volume spike or a pump/dump, wait for the re-test and skip the trade if volume keeps fading on the re-test instead of expanding.",
  "Time Machine: if the replay and the real-history average R disagree in sign, history avg R <= 0, or the verdict is 'even' / lean_stop, REJECT the plan - 'trust neither' means do not trade.",
  "Do not place a limit entry inside an unfilled FVG that sits against a heavily tested (>= 3 touches) S/R cluster; wait for a closed rejection candle away from the cluster or a clean break through it.",
  "Skipping is a valid answer: 'no valid trade now, rescan in 15-30 minutes' beats forcing a marginal setup.",
];
function withPrecautions(prompt, jsonMode = false) {
  if (/^(0|false|no|off)$/i.test(String(process.env.PRECAUTIONS_PROMPT ?? "on"))) return prompt;
  if (String(prompt).includes("MANDATORY PRECAUTIONS")) return prompt; // caller already included them
  const head = `MANDATORY PRECAUTIONS (apply them to your analysis and to any trade plan or verdict; if a rule makes you reject or downgrade a coin, say which rule):\n${PRECAUTION_RULES.map((r, i) => `${i + 1}. ${r}`).join("\n")}\nIf data needed for a rule is missing, say so and downgrade instead of guessing.${jsonMode ? "\nYour required OUTPUT FORMAT below is unchanged (JSON only); use these rules when deciding your verdict." : ""}\n\n`;
  const patternHead = /^(0|false|no|off)$/i.test(String(process.env.CHART_PATTERN_PROMPT ?? "on")) || String(prompt).includes("CHART PATTERN REMINDER") ? "" : `${chartPatternPromptText()}\n\n`;
  const stratHead = /^(0|false|no|off)$/i.test(String(process.env.STRATEGY_PROMPT ?? "on")) || String(prompt).includes("STRATEGY REMINDER") || String(prompt).includes("USER STRATEGIES (mandatory)") || String(prompt).includes("rule-based scanner proposes") ? "" : `${strategyPromptText()}\n\n`;
  const indHead = /^(0|false|no|off)$/i.test(String(process.env.INDICATOR_PROMPT ?? "on")) || String(prompt).includes("INDICATOR REMINDER") ? "" : `${indicatorPromptText()}\n\n`;
  return head + patternHead + stratHead + indHead + prompt;
}

async function callGemini(prompt, temperature = 0.3, json = false) {
  const apiKey = process.env.GEMINI_API_KEY?.trim();
  if (!apiKey) throw new Error("GEMINI_API_KEY Render mein set nahi hai.");
  const model = process.env.GEMINI_MODEL?.trim() || "gemini-2.5-flash";
  const geminiUrl = ["https://generativelanguage", ".googleapis.com", `/v1beta/models/${model}:generateContent`].join("");
  const response = await fetch(geminiUrl, {
    method: "POST",
    headers: { "Content-Type": "application/json", "x-goog-api-key": apiKey },
    body: JSON.stringify({ contents: [{ parts: [{ text: withPrecautions(prompt, json) }] }], generationConfig: { temperature, ...(json ? { responseMimeType: "application/json" } : {}) } }),
    signal: AbortSignal.timeout(90000),
  });
  const data = await response.json();
  if (!response.ok) throw new Error(`Gemini API Error (${response.status}): ${data?.error?.message || JSON.stringify(data)}`);
  const parts = data?.candidates?.[0]?.content?.parts || [];
  const text = parts.map((p) => p.text || "").join("").trim();
  return text || "Gemini se koi jawab nahi mila.";
}

function buildCoinPrompt({ sym, market, interval, source, all, ticker, csv, question, share_analysis, analysis }) {
  let prompt = `You are an expert crypto technical analyst. Analyze the RAW candle data below INDEPENDENTLY. Calculate everything yourself from the data; do not assume anything that is not in the data.

MARKET: ${sym} (${market}) | TIMEFRAME: ${interval} | SOURCE: ${source}
CURRENT PRICE: ${lastOf(all).c}${ticker ? ` | 24h change: ${sig(ticker.pct, 4)}% | 24h high/low: ${ticker.high}/${ticker.low}` : ""}
Candle rows are oldest -> newest, UTC. A row flagged FORMING is still open: use it only for the current price; run indicators and patterns on closed candles only.

TASKS (show your key numbers, label them approximate where you computed them mentally):
1. REGIME: Is this market SIDEWAYS/RANGING, TRENDING or in TRANSITION? Give evidence (range width in ATRs, EMA20/50 slope, number of EMA20 crosses, higher highs/lows or lower highs/lows, ADX if you can estimate). If sideways: range top / bottom / mid, and say whether to fade the edges or wait for a breakout.
2. VOLATILITY: ATR(14) in price and % of price, is volatility expanding or contracting, average candle range %, any squeeze.
3. SUPPORT/RESISTANCE: key levels with approximate number of touches; mark the nearest ones to current price.
4. CANDLESTICK PATTERNS: in the last 5 closed candles (name, bullish/bearish, and whether context makes it meaningful).
5. CHART PATTERNS: double top/bottom, head & shoulders, triangles, wedges, flags, channels, rectangles - with key levels, and status (forming / confirmed / failed).
6. INDICATORS: EMA20/50/200 (if enough data), RSI(14) incl. any divergence, MACD direction, volume vs average (any volume spikes/absorption), Supertrend(10,3) direction, Stochastic RSI, session VWAP (UTC day) and volume-profile POC / value area if you can estimate them.
7. TRENDLINES / LIQUIDITY / STRUCTURE: draw the most respected support and resistance trendlines (touch points, current line value, intact or broken); equal highs / equal lows and untaken swing highs/lows (buy-side / sell-side liquidity) and any recent liquidity sweep (wick beyond a level, close back inside); market structure - last BOS (break of structure) and CHoCH (change of character), and which level, if broken by a close, would flip structure next; unfilled fair value gaps near price; flags/pennants/other geometric shapes.
8. TRADE PLAN: ${MY_STRATEGY_ON ? "check ONLY the user strategies S1, S2, S3, S4, S5, S6, S7 with a PASS/FAIL line per condition, using the multi-timeframe data; name the one that qualifies." : "first name the STRATEGY you use (one of the reminder list, a combination, or your own custom strategy) and why it fits the regime."} Then LONG, SHORT or NO TRADE. If a trade: entry zone, stop loss (justify with ATR/structure), TP1, TP2, approximate R:R, invalidation level, and what confirmation to wait for. If NO TRADE, say what would change your mind. Be critical - challenge weak setups and say clearly if edge is poor.
Keep it concise (under ~700 words), no generic filler.`;

  if (question) prompt += `\n\nEXTRA USER REQUEST: ${question}`;
  if (share_analysis) {
    prompt += `\n\nSECOND OPINION INPUT - the server computed the following (JSON). Compare with your own numbers and explicitly list where you DISAGREE and why:\n${JSON.stringify(analysis)}`;
  }
  prompt += `\n\nCANDLE DATA:\n${csv}`;
  return prompt;
}

function serverFooter(a) {
  const footer = {
    note: "Server-side numbers for cross-checking the AI analysts (computed by code, not by an LLM)",
    verdict: a.sideways.verdict, sideways_score: a.sideways.score, bias: a.trend.bias, structure: a.trend.structure,
    atr14: a.volatility.atr14, atr_pct: a.volatility.atr_pct, volatility_regime: a.volatility.regime,
    adx: a.indicators.adx.value, rsi14: a.indicators.rsi14,
    range: a.sideways.range,
    supports: a.support_resistance.supports.map((s) => s.level),
    resistances: a.support_resistance.resistances.map((s) => s.level),
    candle_patterns: a.candlestick_patterns.map((p) => `${p.pattern} (${p.bias}, ${p.candles_ago} ago)`),
    chart_patterns: a.chart_patterns.map((p) => `${p.pattern} [${p.status}]`),
    trendlines: { support: a.trendlines.support ? `${a.trendlines.support.direction}, now ${a.trendlines.support.line_now}, ${a.trendlines.support.status}` : null, resistance: a.trendlines.resistance ? `${a.trendlines.resistance.direction}, now ${a.trendlines.resistance.line_now}, ${a.trendlines.resistance.status}` : null },
    liquidity: { above: a.liquidity.buy_side_pools_above.map((l) => `${l.level} (${l.kind})`), below: a.liquidity.sell_side_pools_below.map((l) => `${l.level} (${l.kind})`), recent_sweeps: a.liquidity.recent_sweeps_last10.map((x) => `${x.type} @${x.level}, ${x.candles_ago} ago`) },
    market_structure: { trend: a.market_structure.current_trend, recent: a.market_structure.recent_events.slice(0, 3).map((e) => `${e.type} ${e.direction} @${e.broken_level}, ${e.candles_ago} ago`), next_if_close_above: a.market_structure.next_if_close_above, next_if_close_below: a.market_structure.next_if_close_below },
    fair_value_gaps: a.fair_value_gaps.map((g) => `${g.type} ${g.zone.join("-")} (${g.status}, ${g.relation_to_price})`),
  };
  return footer;
}

// DeepSeek V3-0324 through OpenRouter (env: OPENROUTER_API_KEY, optional DEEPSEEK_MODEL)
const DEEPSEEK_LABEL = "DeepSeek V3-0324";
async function callDeepSeek(prompt, temperature = 0.3) {
  const apiKey = process.env.OPENROUTER_API_KEY?.trim();
  if (!apiKey) throw new Error("OPENROUTER_API_KEY Render mein set nahi hai.");
  const model = process.env.DEEPSEEK_MODEL?.trim() || "deepseek/deepseek-chat-v3-0324";
  const url = ["https://openrouter", ".ai", "/api/v1/chat/completions"].join("");
  const response = await fetch(url, {
    method: "POST",
    headers: { "Content-Type": "application/json", Authorization: `Bearer ${apiKey}`, "X-Title": "Gb Crypto MCP" },
    body: JSON.stringify({ model, messages: [{ role: "user", content: withPrecautions(prompt) }], temperature, max_tokens: 3000 }),
    signal: AbortSignal.timeout(120000),
  });
  const data = await response.json().catch(() => ({}));
  if (!response.ok || data?.error) throw new Error(`DeepSeek API Error (${response.status}): ${data?.error?.message || JSON.stringify(data).slice(0, 300)}`);
  const content = data?.choices?.[0]?.message?.content;
  const text = (Array.isArray(content) ? content.map((p) => p?.text || "").join("") : String(content || "")).trim();
  return text || "DeepSeek se koi jawab nahi mila.";
}


// P12: BTC filter - no altcoin longs while BTC/USDT is breaking down on 1h (below its EMA20 AND a fresh bearish BOS/CHoCH or a broken support trendline).
const btcGuardCache = { at: 0, market: null, val: null };
async function btcGuard(market = "spot") {
  if (/^(0|false|no|off)$/i.test(String(process.env.WATCH_BTC_FILTER ?? "true"))) return { block: false, reason: "BTC filter off", checked: false };
  if (btcGuardCache.val && btcGuardCache.market === market && Date.now() - btcGuardCache.at < 180000) return btcGuardCache.val;
  let val;
  try {
    const { candles } = await getKlines("BTCUSDT", "1h", 300, market);
    const a = analyzeCandles(candles, INTERVAL_MS["1h"]);
    const below = a.indicators.price_vs_ema20 === "below";
    const ev = a.market_structure && a.market_structure.recent_events && a.market_structure.recent_events[0];
    const bearBreak = !!(ev && ev.direction === "bearish" && ev.candles_ago <= 3);
    const tl = a.trendlines && a.trendlines.support;
    const tlBroken = !!(tl && /broken/i.test(tl.status));
    const block = below && (bearBreak || tlBroken);
    val = {
      block, checked: true, btc_price: a.meta.current_price, price_vs_ema20: a.indicators.price_vs_ema20,
      reason: block ? `BTC 1h below EMA20 with ${bearBreak ? `fresh bearish ${ev.type} (${ev.candles_ago} candles ago)` : "a broken support trendline"} - no altcoin longs` : "BTC 1h OK",
    };
  } catch (e) {
    val = { block: false, checked: false, error: true, reason: `BTC check failed (${e.message}) - not blocking, verify BTC manually` };
  }
  btcGuardCache.at = Date.now(); btcGuardCache.market = market; btcGuardCache.val = val;
  return val;
}

// =====================================================================
// TIME MACHINE (Monte Carlo replay + history) - ported from trader-timemachine for 24/7 crypto
// =====================================================================
// Replays ONE trade plan before you risk money:
//   1. MONTE CARLO: rebuilds the next N candles thousands of times by re-sampling this coin's OWN past candles
//      (same UTC hour of day +/- 1h, rescaled to the CURRENT volatility), walking the plan bar by bar.
//   2. HISTORY: what the plan's ATR distances / the engine's own signals really did on this coin's past candles.
// Rules (conservative): a candle that touches the hard stop and a target counts as the stop. Soft stop = candle CLOSE beyond it.
// 50% closes at TP1 (stop then moves to entry if move_to_breakeven), 50% runs to TP2. Fees are charged in R.
// It is a simulation built from recent candles, NOT a prediction. News, listings and liquidation cascades can do what the sample never did.
// ===== TIME MACHINE START =====
const TM_SEED = 19;
function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const tmClamp = (x, lo, hi) => Math.min(hi, Math.max(lo, x));
const tmPct = (sorted, q) => (sorted.length ? sorted[Math.min(sorted.length - 1, Math.floor(q * sorted.length))] : null);
const tmRound = (x, d = 1) => (x === null || x === undefined || !Number.isFinite(x) ? null : Number(x.toFixed(d)));

// Pool of past candles as ratios to the previous close, plus the ATR% at that time (for volatility rescaling).
function tmBuildPool(cs, intervalMs, { seasonal = true, windowHours = 1 } = {}) {
  const atrArr = atr(cs, 14);
  const all = [];
  for (let k = 15; k < cs.length; k++) {
    const pc = cs[k - 1].c, a = atrArr[k - 1];
    if (!(pc > 0) || a === null || !(a > 0)) continue;
    all.push({ ro: cs[k].o / pc, rh: cs[k].h / pc, rl: cs[k].l / pc, rc: cs[k].c / pc, ap: a / pc, hr: new Date(cs[k].t).getUTCHours() });
  }
  let byHour = null;
  if (seasonal && intervalMs < 86400e3) {
    byHour = [];
    for (let h = 0; h < 24; h++) {
      const b = all.filter((e) => Math.min((e.hr - h + 24) % 24, (h - e.hr + 24) % 24) <= windowHours);
      byHour.push(b.length >= 60 ? b : all);
    }
  }
  return { all, byHour };
}

// Build + validate a plan. dir: "long" | "short". sl = the stop shown to the trader (soft if sl_hard differs), sl_hard = exchange stop.
function tmMakePlan({ dir, entry, sl, sl_hard, tp1, tp2, atr14, feePct, moveBE }) {
  const sgn = dir === "long" ? 1 : -1;
  const issues = [];
  if (!(entry > 0) || !(sl > 0) || !(tp1 > 0)) issues.push("entry, sl and tp1 must be positive numbers");
  if (sgn * (entry - sl) <= 0) issues.push(`stop ${sl} must be ${dir === "long" ? "below" : "above"} the entry ${entry} for a ${dir}`);
  if (sgn * (tp1 - entry) <= 0) issues.push(`tp1 ${tp1} must be ${dir === "long" ? "above" : "below"} the entry ${entry} for a ${dir}`);
  const t2 = tp2 !== undefined && tp2 !== null ? tp2 : tp1;
  if (sgn * (t2 - tp1) < 0) issues.push(`tp2 ${t2} must be beyond tp1 ${tp1}`);
  const hasSoft = sl_hard !== undefined && sl_hard !== null && Math.abs(sl_hard - sl) > 1e-12;
  const hard = hasSoft ? sl_hard : sl;
  if (hasSoft && sgn * (sl - hard) < 0) issues.push(`hard stop ${hard} must be beyond the soft stop ${sl}`);
  if (issues.length) return { ok: false, issues };
  const risk = Math.abs(entry - sl); // R unit = distance to the stop shown (soft if soft-close mode), like the engine
  return {
    ok: true, dir, sgn, entry, soft: hasSoft ? sl : null, hard, tp1, tp2: t2, risk, moveBE: moveBE !== false,
    feeR: ((feePct || 0) / 100 * entry) / risk,
    rr1: Math.abs(tp1 - entry) / risk, rr2: Math.abs(t2 - entry) / risk,
    atrMult: atr14 > 0 ? { soft: risk / atr14, hard: Math.abs(entry - hard) / atr14, tp1: Math.abs(tp1 - entry) / atr14, tp2: Math.abs(t2 - entry) / atr14 } : null,
  };
}

// Walk one path. nextBar(i) -> {o,h,l,c} | null. Returns { out, tp1First, R, end }.
function tmWalk(nextBar, p, horizon) {
  const gain = (px) => (p.sgn * (px - p.entry)) / p.risk;
  const R1 = gain(p.tp1), R2 = gain(p.tp2);
  let stage = 0, last = p.entry;
  for (let i = 0; i < horizon; i++) {
    const b = nextBar(i);
    if (!b) break;
    last = b.c;
    if (stage === 0) {
      const hardHit = p.sgn > 0 ? b.l <= p.hard : b.h >= p.hard;
      if (hardHit) {
        const px = (p.sgn > 0 ? b.o <= p.hard : b.o >= p.hard) ? b.o : p.hard; // gap through the stop fills at the open
        return { out: "stop", tp1First: false, R: gain(px) - p.feeR, end: px };
      }
      if (p.sgn > 0 ? b.h >= p.tp1 : b.l <= p.tp1) {
        if (R2 <= R1 + 1e-12) return { out: "tp2", tp1First: true, R: R1 - p.feeR, end: p.tp1 }; // single target
        stage = 1;
        continue;
      }
      if (p.soft !== null && (p.sgn > 0 ? b.c <= p.soft : b.c >= p.soft)) return { out: "stop", tp1First: false, R: gain(b.c) - p.feeR, end: b.c };
    } else {
      const stopPx = p.moveBE ? p.entry : p.hard;
      if (p.sgn > 0 ? b.l <= stopPx : b.h >= stopPx) {
        const px = (p.sgn > 0 ? b.o <= stopPx : b.o >= stopPx) ? b.o : stopPx;
        return { out: p.moveBE ? "tp1_then_breakeven" : "tp1_then_stop", tp1First: true, R: 0.5 * R1 + 0.5 * gain(px) - p.feeR, end: px };
      }
      if (p.sgn > 0 ? b.h >= p.tp2 : b.l <= p.tp2) return { out: "tp2", tp1First: true, R: 0.5 * R1 + 0.5 * R2 - p.feeR, end: p.tp2 };
    }
  }
  if (stage === 1) return { out: "tp1_then_open", tp1First: true, R: 0.5 * R1 + 0.5 * gain(last) - p.feeR, end: last };
  return { out: "neither", tp1First: false, R: gain(last) - p.feeR, end: last };
}

function tmSummarize(results, p) {
  const n = results.length;
  if (!n) return null;
  let tp1First = 0, stopFirst = 0, neither = 0, tp2 = 0, green = 0, sumR = 0;
  const ends = [], rs = [];
  for (const r of results) {
    if (r.tp1First) tp1First++;
    if (r.out === "stop") stopFirst++;
    if (r.out === "neither") neither++;
    if (r.out === "tp2") tp2++;
    if (r.tp1First || (r.out === "neither" && p.sgn * (r.end - p.entry) > 0)) green++;
    sumR += r.R; ends.push(r.end); rs.push(r.R);
  }
  ends.sort((a, b) => a - b); rs.sort((a, b) => a - b);
  const pc = (x) => tmRound((x / n) * 100, 1);
  return {
    n, tp1_first_pct: pc(tp1First), stop_first_pct: pc(stopFirst), neither_pct: pc(neither), tp2_pct: pc(tp2), green_pct: pc(green),
    avg_r_net: tmRound(sumR / n, 3), median_r_net: tmRound(tmPct(rs, 0.5), 3),
    end_price: { p05: sig(tmPct(ends, 0.05)), median: sig(tmPct(ends, 0.5)), p95: sig(tmPct(ends, 0.95)) },
    _raw: { tp1First, stopFirst, neither },
  };
}

// Same verdict logic as trader-timemachine, with the fee-adjusted break-even share.
function tmVerdict(s, p) {
  if (!s || s.n < 1) return { code: "no_data", text: "No result." , notes: [] };
  const sides = s._raw.tp1First + s._raw.stopFirst;
  const notes = [];
  if (!sides) return { code: "no_data", text: "Neither side was touched in any replay - horizon too short for these distances.", notes };
  const share = s._raw.tp1First / sides;
  const be = (1 + p.feeR) / (1 + p.rr1);
  const gap = share - be;
  const detail = `TP1 first ${s.tp1_first_pct}% vs stop first ${s.stop_first_pct}% (needs ${tmRound(be * 100, 1)}% of the sides hit to break even at ${tmRound(p.rr1, 2)}R after fees, got ${tmRound(share * 100, 1)}%)`;
  let code, text;
  if (Math.abs(gap) < 0.05) { code = "even"; text = `${Math.abs(p.rr1 - 1) < 0.05 ? "Close to a coin flip" : "Close to break-even"}: ${detail}.`; }
  else if (Math.abs(gap) < 0.15) { code = gap > 0 ? "lean_target" : "lean_stop"; text = `Leans toward the ${gap > 0 ? "target" : "stop"}: ${detail}.`; }
  else { code = gap > 0 ? "strong_target" : "strong_stop"; text = `Strongly toward the ${gap > 0 ? "target" : "stop"}: ${detail}.`; }
  if (s.neither_pct > 40) notes.push(`${s.neither_pct}% of replays hit neither by the end of the horizon; the closing price decides those.`);
  if ((s.avg_r_net > 0 && gap < -0.05) || (s.avg_r_net < 0 && gap > 0.05)) notes.push(`Average R after fees is ${s.avg_r_net}, which points the other way - it comes from the replays that hit neither side.`);
  return { code, text, notes, breakeven_share_pct: tmRound(be * 100, 1), target_share_pct: tmRound(share * 100, 1) };
}

// Monte Carlo: bootstrap the coin's own candles, rescaled to the current volatility.
function tmMonteCarlo(pool, p, { horizon, replays, seed, intervalMs, startMs, curAtrPct, volAdjust }) {
  const rng = mulberry32(seed);
  const stepPools = [];
  for (let i = 0; i < horizon; i++) stepPools.push(pool.byHour ? pool.byHour[new Date(startMs + (i + 1) * intervalMs).getUTCHours()] : pool.all);
  const results = new Array(replays);
  for (let r = 0; r < replays; r++) {
    let price = p.entry;
    results[r] = tmWalk((i) => {
      const bucket = stepPools[i];
      const e = bucket[(rng() * bucket.length) | 0];
      const s = volAdjust ? tmClamp(curAtrPct / e.ap, 0.25, 4) : 1;
      const f = (x) => 1 + (x - 1) * s;
      const o = price * f(e.ro), c = price * f(e.rc);
      const h = Math.max(price * f(e.rh), o, c), l = Math.min(price * f(e.rl), o, c);
      price = c;
      return { o, h, l, c };
    }, p, horizon);
  }
  return results;
}

// History A: the plan's own ATR distances applied at EVERY past candle (large sample, overlapping, direction-agnostic baseline).
function tmHistoryDistances(cs, p, { horizon, feePct, moveBE, maxSamples = 2500 }) {
  if (!p.atrMult) return null;
  const atrArr = atr(cs, 14);
  const first = 30, lastIdx = cs.length - horizon - 1;
  if (lastIdx <= first) return null;
  const step = Math.max(1, Math.ceil((lastIdx - first) / maxSamples));
  const results = [];
  for (let idx = first; idx <= lastIdx; idx += step) {
    const A = atrArr[idx];
    if (!(A > 0)) continue;
    const entry = cs[idx].c, sgn = p.sgn;
    const soft = p.soft !== null ? entry - sgn * p.atrMult.soft * A : null;
    const hard = entry - sgn * p.atrMult.hard * A;
    const q = tmMakePlan({ dir: p.dir, entry, sl: soft !== null ? soft : hard, sl_hard: soft !== null ? hard : undefined, tp1: entry + sgn * p.atrMult.tp1 * A, tp2: entry + sgn * p.atrMult.tp2 * A, atr14: A, feePct, moveBE });
    if (!q.ok) continue;
    results.push(tmWalk((i) => cs[idx + 1 + i] && { o: cs[idx + 1 + i].o, h: cs[idx + 1 + i].h, l: cs[idx + 1 + i].l, c: cs[idx + 1 + i].c }, q, horizon));
  }
  const s = tmSummarize(results, p);
  return s ? { ...s, note: "same ATR distances at every past candle (overlapping samples, so treat as a baseline)" } : null;
}

// History B: every time the ENGINE fired this direction in the past, with ITS OWN levels, walked on the real candles that followed.
function tmHistoryEngine(cs, intervalMs, dir, engineCfg, { horizon, feePct, moveBE, maxEvals = 250 }) {
  const warm = 220, lastIdx = cs.length - horizon - 1;
  if (lastIdx <= warm) return null;
  const step = Math.max(1, Math.ceil((lastIdx - warm) / maxEvals));
  const results = [], fired = [];
  const cool = Math.max(step, Math.floor(horizon / 2));
  let skipUntil = -1;
  const t0 = Date.now();
  for (let idx = warm; idx <= lastIdx; idx += step) {
    if (idx < skipUntil) continue;
    if (Date.now() - t0 > 20000) break; // hard time budget
    let ev;
    try { ev = evaluateSetup(analyzeCandles(cs.slice(Math.max(0, idx - 299), idx + 1), intervalMs), { ...engineCfg, symbol: null }); } catch { continue; }
    const r = ev[dir];
    if (!r || !r.pass) continue;
    const q = tmMakePlan({ dir, entry: r.entry, sl: r.sl, sl_hard: r.sl_hard, tp1: r.tp1, tp2: r.tp2, atr14: r.atr14, feePct, moveBE });
    if (!q.ok) continue;
    const res = tmWalk((i) => cs[idx + 1 + i] && { o: cs[idx + 1 + i].o, h: cs[idx + 1 + i].h, l: cs[idx + 1 + i].l, c: cs[idx + 1 + i].c }, q, horizon);
    results.push(res);
    fired.push(fmt(cs[idx].t));
    skipUntil = idx + cool;
  }
  if (!results.length) return { n: 0, note: "the engine did not fire this direction on the sampled history (its filters are strict) - not enough to judge" };
  const s = tmSummarize(results, { sgn: dir === "long" ? 1 : -1, entry: 0 });
  // end-price percentiles are meaningless across different entries; drop them
  delete s.end_price; delete s.green_pct;
  return { ...s, fired_at: fired.slice(-8), note: "the engine's own signals in this direction on this coin, with their own levels" };
}

const tmStrip = (s) => { if (!s) return s; const { _raw, ...rest } = s; return rest; };

// Fee: round-trip taker fee in % of notional (spot 0.1% each side, USDT-M futures 0.05% each side). Override with fee_pct / TM_FEE_PCT.
function tmFee(market, feePct) {
  if (Number.isFinite(feePct)) return feePct;
  const env = parseFloat(process.env.TM_FEE_PCT);
  if (Number.isFinite(env)) return env;
  return market === "futures" ? 0.1 : 0.2;
}

// Binance / Bybit candles, paged backwards so the pool has enough history (1000 per request).
async function getKlinesDeep(symbol, interval, total, market) {
  const first = await getKlines(symbol, interval, Math.min(total, 1000), market);
  let candles = first.candles;
  const isBinance = first.source.startsWith("Binance");
  for (let guard = 0; candles.length < total && guard < 6; guard++) {
    const endTime = candles[0].t - 1;
    const need = Math.min(1000, total - candles.length);
    let chunk;
    try {
      if (isBinance) {
        const url = market === "futures"
          ? `${HOSTS.binanceFutures}/fapi/v1/klines?symbol=${symbol}&interval=${interval}&limit=${need}&endTime=${endTime}`
          : `${HOSTS.binanceSpot}/api/v3/klines?symbol=${symbol}&interval=${interval}&limit=${need}&endTime=${endTime}`;
        const data = await fetchJson(url);
        chunk = data.map((k) => ({ t: +k[0], o: +k[1], h: +k[2], l: +k[3], c: +k[4], v: +k[5] }));
      } else {
        const category = market === "futures" ? "linear" : "spot";
        const data = await fetchJson(`${HOSTS.bybit}/v5/market/kline?category=${category}&symbol=${symbol}&interval=${BYBIT_INTERVAL[interval]}&limit=${need}&end=${endTime}`);
        chunk = (data?.result?.list || []).slice().reverse().map((k) => ({ t: +k[0], o: +k[1], h: +k[2], l: +k[3], c: +k[4], v: +k[5] }));
      }
    } catch { break; }
    if (!chunk || !chunk.length) break;
    candles = chunk.filter((c) => c.t < candles[0].t).concat(candles);
  }
  return { source: first.source, candles };
}

const TM_DEFAULT_HORIZON = 48;

// Core entry point. Takes a plan (or lets the engine propose one) and returns the replay result.
async function runTimeMachine(input) {
  const {
    symbol, interval = "15m", market = "spot", direction, entry, sl, sl_hard, tp1, tp2,
    replays = 10000, horizon_candles = TM_DEFAULT_HORIZON, seed = TM_SEED, history = true, history_evals = 250,
    history_candles = 1500, vol_adjust = true, seasonal = true, fee_pct, move_to_breakeven = true, candles: given,
  } = input;
  const sym = normalizeSymbol(symbol);
  const ms = INTERVAL_MS[interval];
  if (!ms) throw new Error(`bad interval ${interval}`);
  const horizon = Math.max(4, Math.min(500, Math.floor(horizon_candles)));
  const nReplays = Math.max(500, Math.min(50000, Math.floor(replays)));
  const got = given ? { source: "given", candles: given } : await getKlinesDeep(sym, interval, Math.max(600, Math.min(5000, history_candles)), market);
  const raw = got.candles;
  const cs = lastOf(raw).t + ms > Date.now() ? raw.slice(0, -1) : raw; // never use a candle that is still forming
  if (cs.length < 300) throw new Error(`${sym} ${interval}: only ${cs.length} closed candles available, need at least 300`);
  const atrArr = atr(cs, 14);
  const A = lastOf(atrArr), price = lastOf(cs).c;
  const feePct = tmFee(market, fee_pct);
  const engineCfg = { ...watchConfig(), market };

  // ---- resolve the plan: given levels, or the engine's own signal ----
  let dir = direction, planSource = "given", ev = null;
  let e0 = entry, sl0 = sl, slh0 = sl_hard, t1 = tp1, t2 = tp2;
  if (!(sl0 > 0) || !(t1 > 0)) {
    ev = evaluateSetup(analyzeCandles(cs.slice(-300), ms), { ...engineCfg, symbol: sym });
    const pick = dir ? (ev[dir] && ev[dir].pass ? ev[dir] : null) : ev.signal;
    if (!pick) {
      const why = dir ? `${dir}: ${ev[dir] ? ev[dir].rejected : "n/a"}` : `long: ${ev.long.rejected}; short: ${ev.short.rejected}`;
      throw new Error(`${sym} ${interval}: no stop/target given and the engine has no setup right now (${why}). Pass entry, sl, tp1 (and tp2) to replay your own plan.`);
    }
    dir = pick.direction; e0 = e0 ?? pick.entry; sl0 = pick.sl; slh0 = pick.sl_hard; t1 = pick.tp1; t2 = t2 ?? pick.tp2; planSource = "engine signal";
  }
  e0 = e0 ?? price;
  if (!dir) dir = t1 > e0 ? "long" : "short";
  const plan = tmMakePlan({ dir, entry: e0, sl: sl0, sl_hard: slh0, tp1: t1, tp2: t2, atr14: A, feePct, moveBE: move_to_breakeven });
  if (!plan.ok) throw new Error(`${sym}: invalid plan - ${plan.issues.join("; ")}`);

  const pool = tmBuildPool(cs, ms, { seasonal });
  const results = tmMonteCarlo(pool, plan, { horizon, replays: nReplays, seed, intervalMs: ms, startMs: lastOf(cs).t, curAtrPct: A / price, volAdjust: vol_adjust });
  const mc = tmSummarize(results, plan);
  const verdict = tmVerdict(mc, plan);

  let histDist = null, histEngine = null;
  if (history) {
    histDist = tmHistoryDistances(cs, plan, { horizon, feePct, moveBE: move_to_breakeven });
    histEngine = tmHistoryEngine(cs, ms, dir, engineCfg, { horizon, feePct, moveBE: move_to_breakeven, maxEvals: history_evals });
  }
  const warnings = [];
  if (Math.abs(e0 - price) > 0.5 * A) warnings.push(`Entry ${e0} is ${tmRound(Math.abs(e0 - price) / A, 2)} ATR from the last close ${sig(price)}: the replay assumes the entry fills.`);
  if (histDist && histDist.n >= 100 && histDist.avg_r_net !== null && Math.sign(histDist.avg_r_net) !== Math.sign(mc.avg_r_net) && Math.abs(histDist.avg_r_net - mc.avg_r_net) > 0.1) warnings.push("Replays and history disagree on the sign/size of the average R - trust neither fully.");
  // post-mortem guards: stop sitting on an S/R cluster + the edge gate
  try {
    const aPlan = analyzeCandles(cs.slice(-300), ms);
    const slWarn = slClusterCheck(aPlan, dir, e0, sl0, { ...engineCfg, poolBufAtr: engineCfg.poolBufAtr ?? 0.75, poolMinTouches: engineCfg.poolMinTouches ?? 3 });
    if (slWarn) warnings.push(`SL placement: ${slWarn}`);
  } catch (e) { /* analysis is best-effort here */ }
  const edge_gate = tmEdgeGate(mc, histDist, verdict);

  return {
    symbol: sym, interval, market, source: got.source, seed, replays: nReplays, horizon_candles: horizon,
    horizon_text: `${horizon} x ${interval} candles`, candles_in_pool: pool.all.length, fee_roundtrip_pct: feePct,
    plan_source: planSource, direction: dir,
    plan: { entry: sig(plan.entry), stop_shown: sig(plan.soft !== null ? plan.soft : plan.hard), hard_stop: sig(plan.hard), stop_mode: plan.soft !== null ? "soft-close + hard" : "hard only", tp1: sig(plan.tp1), tp2: sig(plan.tp2), rr_tp1: sig(plan.rr1, 3), rr_tp2: sig(plan.rr2, 3), move_to_breakeven_after_tp1: plan.moveBE, atr14: sig(A) },
    monte_carlo: tmStrip(mc),
    history_same_distances: tmStrip(histDist),
    history_engine_signals: tmStrip(histEngine),
    verdict: verdict.text, verdict_code: verdict.code, verdict_notes: verdict.notes, warnings,
    edge_gate, // { ok:false, reasons:[...] } => do not trade this plan (see TM_EDGE_GATE)
    caveat: "Simulation from this coin's recent candles, not a prediction. News, listings, funding squeezes and liquidation cascades can do what this sample never did. Candles are checked bar by bar, not tick by tick.",
    _plan: plan,
  };
}

const tmPublic = (r) => { const { _plan, ...rest } = r; return rest; };
function tmBrief(r) {
  const h = r.history_engine_signals, d = r.history_same_distances;
  return {
    verdict_code: r.verdict_code, verdict: r.verdict, seed: r.seed,
    edge_ok: r.edge_gate ? r.edge_gate.ok : null, edge_reasons: r.edge_gate ? r.edge_gate.reasons : [],
    tp1_first_pct: r.monte_carlo.tp1_first_pct, stop_first_pct: r.monte_carlo.stop_first_pct, neither_pct: r.monte_carlo.neither_pct,
    avg_r_net: r.monte_carlo.avg_r_net,
    history_engine: h && h.n ? { fired: h.n, tp1_first_pct: h.tp1_first_pct, stop_first_pct: h.stop_first_pct, avg_r_net: h.avg_r_net } : null,
    history_distances_avg_r: d && d.n ? d.avg_r_net : null,
  };
}
const TM_AGAINST = { strong_stop: true };
// Edge gate (1000PEPE / EDEN / CLO post-mortem): a plan needs a positive expectancy in BOTH the replay and the coin's real history.
// "even", "lean_stop", replay-vs-history disagreement or history avg R <= TM_MIN_HIST_AVG_R => do NOT trade ("trust neither" means skip).
// Turn off with env TM_EDGE_GATE=off. Threshold: env TM_MIN_HIST_AVG_R (default 0).
const TM_EDGE_GATE = !/^(0|false|no|off)$/i.test(String(process.env.TM_EDGE_GATE ?? "on"));
const TM_MIN_HIST_AVG_R = Number.isFinite(parseFloat(process.env.TM_MIN_HIST_AVG_R)) ? parseFloat(process.env.TM_MIN_HIST_AVG_R) : 0;
function tmEdgeGate(mc, histDist, verdict) {
  if (!TM_EDGE_GATE) return { ok: true, disabled: true, reasons: [] };
  const reasons = [];
  if (verdict && ["lean_stop", "strong_stop"].includes(verdict.code)) reasons.push("replay leans toward the stop");
  if (verdict && verdict.code === "even") reasons.push("replay is only 'even' (no edge)");
  if (!mc || mc.avg_r_net === null || mc.avg_r_net === undefined) reasons.push("no replay result");
  else if (mc.avg_r_net <= 0) reasons.push(`replay avg R ${mc.avg_r_net} <= 0`);
  if (histDist && histDist.n >= 100 && histDist.avg_r_net !== null && histDist.avg_r_net !== undefined) {
    if (histDist.avg_r_net <= TM_MIN_HIST_AVG_R) reasons.push(`real history (same distances) avg R ${histDist.avg_r_net} <= ${TM_MIN_HIST_AVG_R}`);
    if (mc && Number.isFinite(mc.avg_r_net) && Math.sign(histDist.avg_r_net) !== Math.sign(mc.avg_r_net) && Math.abs(histDist.avg_r_net - mc.avg_r_net) > 0.1) reasons.push("replay and history disagree on the sign of the average R");
  }
  return { ok: reasons.length === 0, reasons };
}
// gate: "soft" blocks only a strong lean toward the stop; "strict" needs a lean toward the target AND positive average R.
function tmBlocks(brief, gate) {
  if (gate === "off" || !brief) return false;
  if (TM_EDGE_GATE && brief.edge_ok === false) return true; // PEPE / EDEN / CLO post-mortem: no edge in replay + history => skip
  if (gate === "strict") return !(["lean_target", "strong_target"].includes(brief.verdict_code) && brief.avg_r_net > 0);
  return !!TM_AGAINST[brief.verdict_code];
}

// ---------- Claude + Gemini picks -> replay each -> consensus tiers ----------
// picks: [{symbol, direction, interval?, entry?, sl?, sl_hard?, tp1?, tp2?}]. Missing levels -> the engine's own signal for that coin/direction.
async function runTimeMachineCompare({ claude_picks = [], gemini_picks = [], deepseek_picks = [], market = "spot", interval = "15m", replays = 5000, horizon_candles = TM_DEFAULT_HORIZON, seed = TM_SEED, history = true, fee_pct }) {
  const sources = { claude: claude_picks, gemini: gemini_picks, deepseek: deepseek_picks };
  const jobs = [];
  for (const [who, list] of Object.entries(sources)) for (const p of list) jobs.push({ who, p });
  if (!jobs.length) throw new Error("give at least one pick in claude_picks / gemini_picks / deepseek_picks");
  const runs = await mapLimit(jobs, 3, async ({ who, p }) => {
    const sym = normalizeSymbol(p.symbol);
    try {
      const r = await runTimeMachine({ symbol: sym, interval: p.interval || interval, market, direction: p.direction, entry: p.entry, sl: p.sl, sl_hard: p.sl_hard, tp1: p.tp1, tp2: p.tp2, replays, horizon_candles, seed, history, history_evals: 120, fee_pct });
      return { who, sym, dir: r.direction, interval: p.interval || interval, ok: true, r };
    } catch (e) {
      return { who, sym, dir: p.direction, interval: p.interval || interval, ok: false, error: e.message };
    }
  });
  const byCoin = new Map();
  for (const x of runs.filter(Boolean)) {
    const k = x.sym;
    if (!byCoin.has(k)) byCoin.set(k, []);
    byCoin.get(k).push(x);
  }
  const good = (c) => ["lean_target", "strong_target"].includes(c);
  const bad = (c) => ["lean_stop", "strong_stop"].includes(c);
  const out = [];
  for (const [sym, xs] of byCoin) {
    const dirs = [...new Set(xs.map((x) => x.dir).filter(Boolean))];
    const who = [...new Set(xs.map((x) => x.who))];
    const oks = xs.filter((x) => x.ok);
    const row = {
      symbol: sym, picked_by: who, directions: dirs,
      plans: xs.map((x) => (x.ok ? { by: x.who, direction: x.dir, plan_source: x.r.plan_source, entry: x.r.plan.entry, stop: x.r.plan.stop_shown, tp1: x.r.plan.tp1, rr_tp1: x.r.plan.rr_tp1, ...tmBrief(x.r) } : { by: x.who, direction: x.dir, error: x.error })),
    };
    let tier, why;
    if (dirs.length > 1) { tier = "D_DISAGREE"; why = `AIs disagree on direction (${xs.map((x) => `${x.who}: ${x.dir}`).join(" vs ")}) - skip`; }
    else if (!oks.length) { tier = "E_NO_RESULT"; why = "no plan could be replayed (see errors)"; }
    else {
      const agreed = who.length >= 2;
      const codes = oks.map((x) => x.r.verdict_code);
      const avg = oks.reduce((s, x) => s + x.r.monte_carlo.avg_r_net, 0) / oks.length;
      row.avg_r_net_all_plans = tmRound(avg, 3);
      if (agreed && codes.every((c) => !bad(c)) && avg > 0) { tier = "A_HIGH"; why = `${who.join(" + ")} agree on ${dirs[0]} and the replay does not argue against it (avg R ${tmRound(avg, 3)})`; }
      else if (agreed && codes.some(bad)) { tier = "C_CONFLICT"; why = "AIs agree but the replay leans toward the stop - the plan levels may be the problem"; }
      else if (agreed) { tier = "B_MEDIUM"; why = "AIs agree, replay is close to break-even / avg R not positive - small size at most"; }
      else if (codes.some(good) && avg > 0) { tier = "B_MEDIUM"; why = `only ${who[0]} picked it, but the replay supports it`; }
      else if (codes.some(bad)) { tier = "D_SKIP"; why = `only ${who[0]} picked it and the replay leans toward the stop`; }
      else { tier = "C_WEAK"; why = `only ${who[0]} picked it and the replay shows no edge`; }
      // post-mortem: no edge in replay AND real history => never A/B, whatever the AIs say
      const edgeFail = oks.filter((x) => x.r.edge_gate && !x.r.edge_gate.ok);
      if (edgeFail.length && (tier === "A_HIGH" || tier === "B_MEDIUM")) { why = `EDGE GATE FAILED (${edgeFail[0].r.edge_gate.reasons.join("; ")}) - was ${tier}: ${why}`; tier = "C_EDGE_FAIL"; }
    }
    out.push({ tier, why, ...row });
  }
  out.sort((a, b) => a.tier.localeCompare(b.tier) || (b.avg_r_net_all_plans ?? -9) - (a.avg_r_net_all_plans ?? -9));
  const both = out.filter((o) => o.picked_by.length >= 2 && o.directions.length === 1).map((o) => o.symbol);
  return {
    market, seed, replays,
    summary: { coins: out.length, picked_by_2plus_AIs_same_direction: both, tier_A_high: out.filter((o) => o.tier === "A_HIGH").map((o) => o.symbol) },
    how_to_read: "A_HIGH = 2+ AIs agree AND the replay does not argue against it. Tiers are a filter, not a promise: each coin's odds are simulated from its recent candles.",
    results: out,
  };
}
// ===== TIME MACHINE END =====

const intervalSchema = z.enum(INTERVALS);
const marketSchema = z.enum(["spot", "futures"]);
const textOut = (t) => ({ content: [{ type: "text", text: t }] });

// =====================================================================
// WATCHER: free 24/7 monitoring -> push notification (ntfy / Telegram)
// =====================================================================
const alertState = new Map(); // "SYMBOL|tf|dir" -> { at, candle }
let cycleRunning = false;
let lastCycle = null;
const activeSignals = []; // { symbol, key, at } - alerts sent recently (max N open ideas at a time)
function pruneActive(ttlMin) {
  const cutoff = Date.now() - ttlMin * 60000;
  for (let k = activeSignals.length - 1; k >= 0; k--) if (activeSignals[k].at < cutoff) activeSignals.splice(k, 1);
}

function watchConfig() {
  const list = (v) => String(v || "").split(",").map((x) => x.trim()).filter(Boolean);
  const num = (v, d) => { const x = parseFloat(v); return Number.isFinite(x) ? x : d; };
  const gate = String(process.env.GEMINI_GATE || "soft").toLowerCase();
  return {
    symbols: list(process.env.WATCH_SYMBOLS).map(normalizeSymbol),
    intervals: list(process.env.WATCH_INTERVALS || "5m,15m").filter((i) => INTERVALS.includes(i)),
    market: process.env.WATCH_MARKET === "futures" ? "futures" : "spot",
    topMovers: Math.max(0, Math.floor(num(process.env.WATCH_TOP_MOVERS, 0))),
    minVolume: num(process.env.WATCH_MIN_VOLUME, 20000000),
    minScore: num(process.env.WATCH_MIN_SCORE, 10),
    minRR: num(process.env.WATCH_MIN_RR, 1.5),
    minRewardPct: num(process.env.WATCH_MIN_REWARD_PCT, 0.25),
    cooldownMin: num(process.env.WATCH_COOLDOWN_MIN, 60),
    gate: ["off", "soft", "strict"].includes(gate) ? gate : "soft",
    maxGeminiPerCycle: Math.floor(num(process.env.WATCH_MAX_GEMINI, 3)),
    maxPairs: Math.floor(num(process.env.WATCH_MAX_PAIRS, 40)),
    // DeepSeek second reviewer (needs OPENROUTER_API_KEY). DEEPSEEK_GATE = off | soft | strict
    deepseekGate: (() => {
      const g = String(process.env.DEEPSEEK_GATE || (process.env.OPENROUTER_API_KEY?.trim() ? "soft" : "off")).toLowerCase();
      return process.env.OPENROUTER_API_KEY?.trim() && ["off", "soft", "strict"].includes(g) ? g : "off";
    })(),
    // precautions
    riskPct: num(process.env.WATCH_RISK_PCT, 2),
    minSlAtr: num(process.env.WATCH_MIN_SL_ATR, 1.5),
    minSlAtrHighVol: num(process.env.WATCH_MIN_SL_ATR_HIGHVOL, 2.0),
    highVolPctile: num(process.env.WATCH_HIGHVOL_PCTILE, 90),
    minRelVol: num(process.env.WATCH_MIN_REL_VOL, 0.5),
    spikeAtr: num(process.env.WATCH_SPIKE_ATR, 2.0),
    maxChaseAtr: num(process.env.WATCH_MAX_CHASE_ATR, 0.8),
    maxLeverage: Math.max(1, Math.floor(num(process.env.WATCH_MAX_LEVERAGE, 10))),
    maxActive: Math.max(1, Math.floor(num(process.env.WATCH_MAX_ACTIVE, 2))),
    signalTtlMin: num(process.env.WATCH_SIGNAL_TTL_MIN, 120),
    usOpenGuardMin: num(process.env.WATCH_US_OPEN_GUARD_MIN, 15),
    // stop-hunt guard
    noTradePctile: num(process.env.WATCH_NO_TRADE_ATR_PCTILE, 95),
    shockTrMult: num(process.env.WATCH_SHOCK_TR_MULT, 3.5),
    extRsi: num(process.env.WATCH_EXT_RSI, 78),
    extVwapAtr: num(process.env.WATCH_EXT_VWAP_ATR, 3.5),
    extendedVwapAtr: num(process.env.WATCH_EXTENDED_VWAP_ATR, 0),
    slBuf: [num(process.env.WATCH_SL_BUF_NORMAL, 0.5), num(process.env.WATCH_SL_BUF_ELEVATED, 0.75), num(process.env.WATCH_SL_BUF_HIGH, 1.5)],
    poolBufAtr: num(process.env.WATCH_POOL_BUF_ATR, 0.75),
    emergencyFactor: num(process.env.WATCH_EMERGENCY_FACTOR, 1.5),
    minBlendedRR: num(process.env.WATCH_MIN_BLENDED_RR, 1.8),
    monitorCloses: !/^(0|false|no|off)$/i.test(String(process.env.WATCH_MONITOR_CLOSES ?? "true")),
    // post-mortem precautions
    maxRsi: num(process.env.WATCH_MAX_RSI, 70),
    blockOppWarnings: !/^(0|false|no|off)$/i.test(String(process.env.WATCH_BLOCK_OPP_WARNINGS ?? "true")),
    minDiGap: num(process.env.WATCH_MIN_DI_GAP, 5),
    maxBiasConflicts: num(process.env.WATCH_MAX_BIAS_CONFLICTS, 3),
    maxTp1Atr: num(process.env.WATCH_MAX_TP1_ATR, 3),
    maxTp2Atr: num(process.env.WATCH_MAX_TP2_ATR, 5),
    entryExpiryCandles: Math.floor(num(process.env.WATCH_ENTRY_EXPIRY_CANDLES, 6)),
    cancelRunAtr: num(process.env.WATCH_CANCEL_RUN_ATR, 1.5),
    // loss post-mortem (1000PEPE long / EDEN short, 2026-12-17)
    emaAlignBlock: !/^(0|false|no|off)$/i.test(String(process.env.WATCH_EMA_ALIGN_BLOCK ?? "true")),
    blockSidewaysMid: !/^(0|false|no|off)$/i.test(String(process.env.WATCH_BLOCK_SIDEWAYS_MID ?? "true")),
    spikeCooldownRelVol: num(process.env.WATCH_SPIKE_COOLDOWN_REL_VOL, 3),
    poolMinTouches: num(process.env.WATCH_POOL_MIN_TOUCHES, 3),
    // Time Machine gate (replays every signal 4000x on the coin's own candles). TM_GATE = off | soft | strict
    //   soft  = block only when the replay leans STRONGLY toward the stop;  strict = need a lean toward the target AND avg R > 0
    tmGate: (() => { const g = String(process.env.TM_GATE || "soft").toLowerCase(); return ["off", "soft", "strict"].includes(g) ? g : "soft"; })(),
    tmReplays: Math.floor(num(process.env.TM_REPLAYS, 4000)),
    tmHorizon: Math.floor(num(process.env.TM_HORIZON, TM_DEFAULT_HORIZON)),
    stockPerps: list(process.env.WATCH_STOCK_PERPS || "MSTR,COIN,TSLA,NVDA,AAPL,AMZN,GOOGL,META,MSFT,HOOD,CRCL,SOXS,SOXL,QQQ,SPY").map((x) => x.toUpperCase()),
  };
}

async function sendNotification(title, message, priority = 4) {
  const sent = [];
  const topic = process.env.NTFY_TOPIC?.trim();
  if (topic) {
    try {
      const host = ["https://ntfy", ".sh"].join("");
      const r = await fetch(host, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ topic, title, message, priority, tags: ["chart_with_upwards_trend"] }),
        signal: AbortSignal.timeout(15000),
      });
      sent.push(r.ok ? "ntfy" : `ntfy failed (${r.status})`);
    } catch (e) {
      sent.push(`ntfy error: ${e.message}`);
    }
  }
  const tgToken = process.env.TELEGRAM_BOT_TOKEN?.trim();
  const tgChat = process.env.TELEGRAM_CHAT_ID?.trim();
  if (tgToken && tgChat) {
    try {
      const host = ["https://api", ".telegram", ".org"].join("");
      const r = await fetch(`${host}/bot${tgToken}/sendMessage`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ chat_id: tgChat, text: `${title}\n\n${message}` }),
        signal: AbortSignal.timeout(15000),
      });
      sent.push(r.ok ? "telegram" : `telegram failed (${r.status})`);
    } catch (e) {
      sent.push(`telegram error: ${e.message}`);
    }
  }
  if (!sent.length) sent.push("no notifier configured (set NTFY_TOPIC or TELEGRAM_BOT_TOKEN + TELEGRAM_CHAT_ID)");
  return sent;
}

async function aiConfirm(provider, sg, all, intervalMs) {
  const prompt = `You are a strict, skeptical crypto trade reviewer. A rule-based scanner proposes the trade below. Judge it INDEPENDENTLY from the raw candles (oldest -> newest, UTC; a row flagged FORMING is still open).

PROPOSED: ${sg.direction.toUpperCase()} ${sg.symbol} (${sg.market}) on ${sg.interval}
entry ${sg.entry}, stop ${sg.sl}${sg.stop_mode === "soft-close + hard" ? ` (soft: exit on a 5m close beyond it; hard stop ${sg.sl_hard})` : " (hard stop)"}, TP1 ${sg.tp1}, TP2 ${sg.tp2}, R:R to TP1 ${sg.rr_tp1}
Scanner reasons: ${sg.reasons.join("; ")}
Scanner warnings: ${sg.warnings.join("; ") || "none"}

Reply with ONLY a JSON object: {"verdict":"APPROVE" or "REJECT","confidence":0-100,"reason":"max 30 words","key_risk":"max 15 words"}.
REJECT if the stop is badly placed, the target is blocked by nearby structure, the move is already extended or late, or the setup contradicts the candles.
ALSO REJECT if any of these precautions fail: no closed candle confirming the direction; price sits mid-range inside a Bollinger squeeze or on dead volume without a volume breakout; a spike candle (>2 ATR) just printed; the stop is tighter than about 1 ATR or sits inside obvious liquidity (equal highs/lows, just beyond a recent wick); the entry chases price far beyond the trigger candle; the stop sits on or just behind a multi-touch (>=3) support/resistance cluster or equal highs/lows; price is on the wrong side of BOTH EMA20 and EMA50 with no fresh CHoCH; the market is a strong sideways range and the entry is mid-range; a >=3x volume spike printed in the last 12 candles and volume keeps fading.

${toCsv(all.slice(-120), intervalMs)}`;
  const text = provider === "deepseek" ? await callDeepSeek(prompt, 0.2) : await callGemini(prompt, 0.2, true);
  const m = text.match(/\{[\s\S]*\}/);
  const j = JSON.parse(m ? m[0] : text);
  return {
    verdict: String(j.verdict || "").toUpperCase().includes("APPROVE") ? "APPROVE" : "REJECT",
    confidence: Number.isFinite(Number(j.confidence)) ? Number(j.confidence) : null,
    reason: String(j.reason || "").slice(0, 300),
    key_risk: String(j.key_risk || "").slice(0, 200),
  };
}
const geminiConfirm = (sg, all, intervalMs) => aiConfirm("gemini", sg, all, intervalMs);
const deepseekConfirm = (sg, all, intervalMs) => aiConfirm("deepseek", sg, all, intervalMs);

// JBB_MODE: "add" (default: JBB signals + old engine), "only" (JBB signals only), "off"
async function applyJbb(ev, a, candles, symbol, interval, market, cfg) {
  const mode = String(process.env.JBB_MODE || "add").toLowerCase();
  const lsOn = String(process.env.LS_MODE || "on").toLowerCase() !== "off";
  if (mode === "off" && !lsOn) return ev;
  const base = mode === "only" ? { ...ev, signal: null } : ev;
  const intervalMs = INTERVAL_MS[interval];
  const closed = candles.filter((c) => c.t + intervalMs <= Date.now());
  const found = [...(lsOn ? lsScan(closed) : []), ...(mode === "off" ? [] : jbbScan(closed, intervalMs))];
  const notes = [];
  // basic safety guards still apply to JBB signals
  const pct = a.volatility.atr_percentile_last100, shock = a.recent_range?.max_tr12_vs_median;
  if (pct >= 95) notes.push("blocked: extreme volatility");
  if (shock > 3.5) notes.push("blocked: shock candle in last 12");
  if (cfg.symbol !== null && isStockPerp(symbol, cfg.stockPerps || []) && inUsOpenWindow(new Date(), cfg.usOpenGuardMin ?? 15)) notes.push("blocked: US market open window");
  if (found.length && notes.length) return { ...base, jbb: { found: found.map((x) => x.setup), notes } };
  if (new Set(found.map((x) => x.direction)).size > 1) return { ...base, jbb: { notes: ["long and short setups conflict"] } };

  let pick = null;
  for (const x of found) {
    if (x.id === "C") {
      try {
        const { candles: h } = await getKlines(symbol, "1h", 120, market);
        const cl = h.filter((c) => c.t + 3600e3 <= Date.now()).map((c) => c.c);
        const e = lastOf(ema(cl, 50));
        if (e === null || (x.direction === "long" ? lastOf(cl) <= e : lastOf(cl) >= e)) { notes.push("Setup C rejected: 1h trend disagrees"); continue; }
      } catch (err) { notes.push(`Setup C skipped: 1h data unavailable (${err.message})`); continue; }
    }
    pick = x; break;
  }
  if (!pick) return { ...base, jbb: { notes } };
  if (base.signal && base.signal.direction !== pick.direction) return { ...base, signal: null, jbb: { notes: [`${pick.setup} is opposite to the old engine signal - no trade`] } };

  const risk = Math.abs(pick.entry - pick.sl), L = pick.direction === "long";
  const riskPct = (risk / pick.entry) * 100;
  const atrX = (x) => sig(Math.abs(x - pick.entry) / pick.atr, 3);
  const size = positionPlan(riskPct, false, { ...cfg, riskPct: cfg.riskPct ?? 2, maxLeverage: cfg.maxLeverage ?? 10, market });
  if (!size.ok) return { ...base, jbb: { notes: [...notes, `${pick.setup} rejected: ${size.why}`] } };
  const signal = {
    pass: true, direction: pick.direction, setup: pick.setup, score: (cfg.minScore ?? 10) + 1,
    entry: sig(pick.entry), sl: sig(pick.sl), stop_mode: "hard", risk_pct: sig(riskPct, 3),
    tp1: sig(pick.tp1), tp2: sig(pick.tp2), rr_tp1: sig(Math.abs(pick.tp1 - pick.entry) / risk, 3),
    reward_pct: sig((Math.abs(pick.tp1 - pick.entry) / pick.entry) * 100, 3),
    sl_atr: atrX(pick.sl), tp1_atr: atrX(pick.tp1), tp2_atr: atrX(pick.tp2), target_notes: [],
    entry_valid_candles: 3, cancel_if_price_beyond: sig(pick.entry + (L ? 1 : -1) * 0.8 * pick.atr),
    reasons: pick.reasons, warnings: [pick.exit],
    position: size.plan,
  };
  return { ...base, signal, jbb: { notes } };
}

function formatSignal(sg) {
  const lines = [
    `${sg.symbol} ${sg.interval} (${sg.market}) - ${sg.setup}`,
    sg.stop_mode === "soft-close + hard"
      ? `Entry ~${sg.entry} | EXIT if a 5m candle CLOSES beyond ${sg.sl_soft} | HARD SL on exchange ${sg.sl_hard} (${sg.risk_pct}% of price)`
      : `Entry ~${sg.entry} | HARD SL on exchange ${sg.sl} (${sg.risk_pct}% of price)`,
    `TP1 ${sg.tp1} (${sg.rr_tp1}R, +${sg.reward_pct}%) | TP2 ${sg.tp2}`,
    `Score ${sg.score} | closed candle ${sg.candle} UTC | SL ${sg.sl_atr} ATR, TP1 ${sg.tp1_atr} ATR, TP2 ${sg.tp2_atr} ATR${sg.target_notes && sg.target_notes.length ? ` (${sg.target_notes.join(", ")})` : ""}`,
    `Entry valid ${sg.entry_valid_candles} candles; cancel if price runs beyond ${sg.cancel_if_price_beyond}. Re-fetch if this alert is >30 min old or price moved >0.5 ATR.`,
    `Why: ${sg.reasons.slice(0, 5).join("; ")}`,
  ];
  if (sg.warnings.length) lines.push(`Watch out: ${sg.warnings.slice(0, 3).join("; ")}`);
  if (sg.position) {
    const p = sg.position;
    lines.push(`Size: risk ${p.account_risk_pct}% of account -> position ${p.notional_x_account}x account, ${p.suggested_leverage ? `leverage ~${p.suggested_leverage}x ${p.margin_mode}` : p.leverage} (${p.note})`);
  }
  lines.push("Rules: enter only on a confirming closed candle, hard SL always on the exchange, max 2 open ideas, no chasing.");
  if (sg.time_machine && sg.time_machine.verdict) {
    const t = sg.time_machine;
    lines.push(`Time Machine (${t.replays || "?"} replays, seed ${t.seed}): TP1 first ${t.tp1_first_pct}% | stop first ${t.stop_first_pct}% | neither ${t.neither_pct}% | avg R after fees ${t.avg_r_net} - ${t.verdict}${t.history_engine ? ` | History: engine fired ${t.history_engine.fired}x here, TP1 ${t.history_engine.tp1_first_pct}% / stop ${t.history_engine.stop_first_pct}%` : ""}`);
  } else if (sg.time_machine && sg.time_machine.error) {
    lines.push(`Time Machine: unavailable (${sg.time_machine.error})`);
  }
  if (sg.deepseek) {
    lines.push(`${DEEPSEEK_LABEL}: ${sg.deepseek.verdict}${sg.deepseek.confidence != null ? ` (${sg.deepseek.confidence}%)` : ""}${sg.deepseek.reason ? ` - ${sg.deepseek.reason}` : ""}${sg.deepseek.key_risk ? ` | Risk: ${sg.deepseek.key_risk}` : ""}`);
  }
  if (sg.gemini) {
    lines.push(`Gemini: ${sg.gemini.verdict}${sg.gemini.confidence != null ? ` (${sg.gemini.confidence}%)` : ""}${sg.gemini.reason ? ` - ${sg.gemini.reason}` : ""}${sg.gemini.key_risk ? ` | Risk: ${sg.gemini.key_risk}` : ""}`);
  }
  lines.push("Signal only, not financial advice. Verify the chart and size your position before entering.");
  return lines.join("\n");
}

async function runWatchCycle({ dry = false } = {}) {
  const cfg = watchConfig();
  const t0 = Date.now();
  const summary = { started: new Date(t0).toISOString(), dry, market: cfg.market, intervals: cfg.intervals, symbols: [], checked: 0, signals: [], notified: [], skipped: [], errors: [] };
  lastCycle = summary;
  if (!cfg.intervals.length) { summary.errors.push("WATCH_INTERVALS has no valid interval"); return summary; }

  const symbols = [...cfg.symbols];
  if (cfg.topMovers > 0) {
    try {
      const { tickers } = await getTickers(cfg.market);
      const movers = tickers
        .filter((t) => t.symbol.endsWith("USDT") && !STABLE_BASES.has(t.symbol.slice(0, -4)) && t.quoteVol >= cfg.minVolume && Number.isFinite(t.pct))
        .sort((a, b) => Math.abs(b.pct) - Math.abs(a.pct))
        .slice(0, cfg.topMovers)
        .map((t) => t.symbol);
      for (const s of movers) if (!symbols.includes(s)) symbols.push(s);
    } catch (e) {
      summary.errors.push(`top movers: ${e.message}`);
    }
  }
  if (!symbols.length) { summary.errors.push("Nothing to watch: set WATCH_SYMBOLS (comma separated) and/or WATCH_TOP_MOVERS"); return summary; }
  summary.symbols = symbols;

  const pairs = [];
  for (const s of symbols) for (const iv of cfg.intervals) pairs.push({ s, iv });
  pairs.splice(cfg.maxPairs);

  const evals = await mapLimit(pairs, 5, async ({ s, iv }) => {
    try {
      const { candles } = await getKlines(s, iv, 300, cfg.market);
      const a = analyzeCandles(candles, INTERVAL_MS[iv]);
      const ev = await applyJbb(evaluateSetup(a, { ...cfg, symbol: s }), a, candles, s, iv, cfg.market, { ...cfg, symbol: s });
      return { s, iv, a, ev, candles };
    } catch (e) {
      summary.errors.push(`${s} ${iv}: ${e.message}`);
      return null;
    }
  });
  summary.checked = evals.filter(Boolean).length;

  const candidates = [];
  for (const r of evals) {
    if (!r || !r.ev.signal) continue;
    const signal = { symbol: r.s, interval: r.iv, market: cfg.market, candle: r.a.meta.last_closed_candle, ...r.ev.signal };
    const key = `${r.s}|${r.iv}|${signal.direction}`;
    if (signal.direction === "long" && r.s !== "BTCUSDT") {
      const bg = await btcGuard(cfg.market);
      if (bg.block) { summary.skipped.push(`${key} (${bg.reason})`); continue; }
    }
    const prev = alertState.get(key);
    if (prev && (prev.candle === signal.candle || Date.now() - prev.at < cfg.cooldownMin * 60000)) {
      summary.skipped.push(`${key} (cooldown / same candle)`);
      continue;
    }
    candidates.push({ key, signal, r });
  }
  candidates.sort((x, y) => y.signal.score - x.signal.score);
  summary.signals = candidates.map((c) => ({ key: c.key, setup: c.signal.setup, score: c.signal.score, entry: c.signal.entry, sl: c.signal.sl, tp1: c.signal.tp1 }));
  if (dry) { summary.durationMs = Date.now() - t0; return summary; }

  let geminiCalls = 0, deepseekCalls = 0;
  for (const c of candidates) {
    const { signal, r } = c;
    // precaution: max N open ideas at a time, and never two ideas on the same coin
    pruneActive(cfg.signalTtlMin);
    if (activeSignals.length >= cfg.maxActive) { summary.skipped.push(`${c.key} (max ${cfg.maxActive} open ideas already - wait for them to finish)`); continue; }
    if (activeSignals.some((x) => x.symbol === signal.symbol)) { summary.skipped.push(`${c.key} (idea on ${signal.symbol} already open)`); continue; }

    // Time Machine first: it is free (no AI quota) and removes plans whose own candles say they lose
    if (cfg.tmGate !== "off") {
      try {
        const tm = await runTimeMachine({ symbol: signal.symbol, interval: signal.interval, market: cfg.market, direction: signal.direction, entry: signal.entry, sl: signal.sl, sl_hard: signal.sl_hard, tp1: signal.tp1, tp2: signal.tp2, replays: cfg.tmReplays, horizon_candles: cfg.tmHorizon, history: false });
        signal.time_machine = { ...tmBrief(tm), replays: tm.replays };
        if (tmBlocks(signal.time_machine, cfg.tmGate)) {
          summary.skipped.push(`${c.key} (Time Machine ${cfg.tmGate}: ${tm.edge_gate && !tm.edge_gate.ok ? "edge gate - " + tm.edge_gate.reasons.join("; ") : tm.verdict})`);
          alertState.set(c.key, { at: 0, candle: signal.candle });
          continue;
        }
      } catch (e) {
        signal.time_machine = { error: e.message.slice(0, 160) }; // never block a signal because the replay itself failed
      }
    }
    let g = null, d = null;
    if (cfg.gate !== "off") {
      if (geminiCalls < cfg.maxGeminiPerCycle) {
        geminiCalls++;
        try { g = await geminiConfirm(signal, r.candles, INTERVAL_MS[r.iv]); }
        catch (e) { g = { verdict: "ERROR", reason: e.message.slice(0, 200) }; }
      } else g = { verdict: "SKIPPED", reason: "Gemini call limit per cycle reached" };
    }
    if (cfg.deepseekGate !== "off") {
      if (deepseekCalls < cfg.maxGeminiPerCycle) {
        deepseekCalls++;
        try { d = await deepseekConfirm(signal, r.candles, INTERVAL_MS[r.iv]); }
        catch (e) { d = { verdict: "ERROR", reason: e.message.slice(0, 200) }; }
      } else d = { verdict: "SKIPPED", reason: "DeepSeek call limit per cycle reached" };
    }
    signal.gemini = g;
    signal.deepseek = d;
    const isBlocked = (v, gate) => v && (v.verdict === "REJECT" || (gate === "strict" && v.verdict !== "APPROVE"));
    const blockedByG = isBlocked(g, cfg.gate), blockedByD = isBlocked(d, cfg.deepseekGate);
    if (blockedByG || blockedByD) {
      const why = [blockedByG ? `Gemini ${g.verdict}: ${g.reason || ""}` : null, blockedByD ? `${DEEPSEEK_LABEL} ${d.verdict}: ${d.reason || ""}` : null].filter(Boolean).join(" | ");
      summary.skipped.push(`${c.key} (${why})`);
      alertState.set(c.key, { at: 0, candle: signal.candle });
      continue;
    }
    const sent = await sendNotification(`${signal.direction.toUpperCase()} ${signal.symbol} ${signal.interval}`, formatSignal(signal), signal.score >= cfg.minScore + 3 ? 5 : 4);
    alertState.set(c.key, { at: Date.now(), candle: signal.candle });
    activeSignals.push({ symbol: signal.symbol, key: c.key, at: Date.now() });
    summary.notified.push({ key: c.key, score: signal.score, via: sent, gemini: g ? g.verdict : "off", deepseek: d ? d.verdict : "off" });
  }
  summary.durationMs = Date.now() - t0;
  return summary;
}

const keyOk = (req) => {
  const k = process.env.CRON_KEY?.trim();
  return !!k && String(req.query.key || "") === k;
};

// Call this every 5 min from a free cron service (e.g. cron-job.org). It also keeps a sleeping Render free instance awake.
app.get("/cron", async (req, res) => {
  if (!keyOk(req)) return res.status(401).json({ error: "bad or missing key (set CRON_KEY env var, then call /cron?key=YOURKEY)" });
  if (req.query.status === "1") return res.json({ running: cycleRunning, last: lastCycle });
  if (req.query.dry === "1") {
    try { return res.json(await runWatchCycle({ dry: true })); } catch (e) { return res.status(500).json({ error: e.message }); }
  }
  if (cycleRunning) return res.json({ status: "busy - previous cycle still running" });
  cycleRunning = true;
  res.json({ status: "started" });
  runWatchCycle().catch((e) => console.error("watch cycle error:", e.message)).finally(() => { cycleRunning = false; });
});

// Relay: lets another deployment of this server use THIS server's outgoing IP for public Binance GETs.
app.get("/relay", async (req, res) => {
  if (!RELAY_KEY || !safeEq(req.get("x-relay-key") || "", RELAY_KEY)) return res.status(401).json({ relay_error: "bad or missing relay key" });
  let u;
  try { u = new URL(String(req.query.u || "")); } catch { return res.status(400).json({ relay_error: "bad url" }); }
  if (u.protocol !== "https:" || !BINANCE_HOSTS.has(u.hostname) || !/^\/(api|fapi)\//.test(u.pathname)) return res.status(400).json({ relay_error: "host/path not allowed" });
  const fwd = {};
  const mbx = req.get("x-mbx-apikey");
  if (mbx) fwd["X-MBX-APIKEY"] = mbx;
  try {
    const r = await directFetch(u.toString(), fwd);
    res.status(r.status).set("X-Relay-Upstream", "1").type("application/json").send(r.text);
  } catch (e) {
    if (e.budget) return res.status(503).set("X-Relay-Upstream", "1").json({ code: -1003, msg: "relay weight budget used up" });
    res.status(502).json({ relay_error: e.message });
  }
});

function buildBinanceStatus() {
  const now = Date.now();
  return {
    routes: BIN_ROUTES.map((r) => {
      const st = routeState.get(r.name);
      const eps = [...routeState.entries()].filter(([k, v]) => k.startsWith(r.name + ":") && v.until > now).map(([k, v]) => ({ endpoint: k.slice(r.name.length + 1), resumes_in_min: Math.ceil((v.until - now) / 60000), reason: String(v.reason).slice(0, 120) }));
      return { name: r.name, relay: r.relay || null, paused: !!(st && st.until > now), resumes_in_min: st && st.until > now ? Math.ceil((st.until - now) / 60000) : 0, reason: st?.reason || null, fails: st?.fails || 0, paused_endpoints: eps };
    }),
    api_keys_configured: binanceKeyPool().map((k) => ({ name: k.name, cooling_down: (keyBadUntil.get(k.name) || 0) > now })),
    cache: { ttl_sec: BIN_CACHE_MS / 1000, entries: binCache.size },
    weight: { used_last_60s: wUsed(), own_budget_per_min: W_BUDGET, binance_reported_used_1m: lastUsedHeader.v || null, reported_age_sec: lastUsedHeader.at ? Math.round((Date.now() - lastUsedHeader.at) / 1000) : null },
    websocket_tickers: Object.fromEntries(Object.entries(wsTick).map(([m, st]) => [m, { enabled: WS_ENABLED, status: st.status, symbols: st.map.size, last_message_sec_ago: st.lastMsg ? Math.round((Date.now() - st.lastMsg) / 1000) : null, reconnects: st.reconnects, error: st.err }])),
    kline_ws: buildKlineWsStatus(),
    market_data_uses_env_keys: process.env.BINANCE_DATA_USE_KEY !== "0" && binanceKeyPool().length > 0,
    relay_server_enabled: !!RELAY_KEY,
    recent_errors: recentErrors.slice(-15),
  };
}

app.get("/binance-status", (req, res) => {
  if (!keyOk(req)) return res.status(401).json({ error: "bad or missing key" });
  res.json(buildBinanceStatus());
});

// =====================================================================
// BOT RELAY: Claude (MCP tool) -> this server -> Termux bot polls plans and posts status
// Env: BOT_KEY (shared secret with the Termux bot), BOT_STORE_PATH (default /tmp/bot_store.json), MIN_RR (default 1.4)
// =====================================================================
const BOT_KEY = String(process.env.BOT_KEY || "").trim();
const BOT_STORE_PATH = process.env.BOT_STORE_PATH || "/tmp/bot_store.json";
const MIN_RR = Number.isFinite(Number(process.env.MIN_RR)) && process.env.MIN_RR ? Number(process.env.MIN_RR) : 1.4;
const botStore = { seq: Date.now(), plans: [],   // starts at the clock, so a restart can never hand out numbers the bot has already passed
   status: {}, events: [], heartbeat: null };
try { Object.assign(botStore, JSON.parse(fs.readFileSync(BOT_STORE_PATH, "utf8"))); } catch {}
const saveBot = () => { try { fs.writeFileSync(BOT_STORE_PATH, JSON.stringify(botStore)); } catch {} };
const botAuth = (req) => !!BOT_KEY && safeEq(req.get("x-bot-key") || "", BOT_KEY);

function validateTradePlan(a) {
  const errors = [];
  const long = a.direction === "long";
  const sym = String(a.symbol || "").toUpperCase().trim();
  if (!/^[A-Z0-9]{2,20}USDT$/.test(sym)) errors.push("symbol must be a USDT pair like ICNTUSDT");
  const { entry_low: lo, entry_high: hi, sl, tp1, tp2, tp3 } = a;
  if (lo > hi) errors.push("entry_low must be <= entry_high");
  if (long && !(sl < lo && hi < tp1)) errors.push("long needs sl < entry_low <= entry_high < tp1");
  if (!long && !(sl > hi && lo > tp1)) errors.push("short needs tp1 < entry_low <= entry_high < sl");
  const tps = [tp1, tp2, tp3].filter((x) => x != null);
  const sorted = [...tps].sort((x, y) => (long ? x - y : y - x));
  if (tps.some((x, i) => x !== sorted[i])) errors.push("tp levels must be in order of distance from entry");
  const worst = long ? hi : lo;
  const risk = Math.abs(worst - sl);
  let rr1 = null, rr2 = null, slPct = null;
  if (risk > 0) {
    rr1 = Math.abs(tp1 - worst) / risk;
    rr2 = tp2 != null ? Math.abs(tp2 - worst) / risk : null;
    slPct = (risk / worst) * 100;
    if (rr1 < MIN_RR) errors.push(`TP1 RR ${rr1.toFixed(2)} is below ${MIN_RR} (measured from the worst-case entry ${worst})`);
    if (slPct < 0.3 || slPct > 8) errors.push(`SL distance ${slPct.toFixed(2)}% is outside 0.3-8%`);
  } else errors.push("zero risk distance");
  if (String(a.trigger_type || "").startsWith("close_") && a.trigger_level == null) errors.push("trigger_level is required for close_above/close_below");
  if (a.trigger_type === "reject" && a.touch_level == null) errors.push("touch_level is required for trigger_type reject");
  if ((a.mode === "live" || a.mode === "both") && a.tm_verdict !== "pass") errors.push("live/both mode needs tm_verdict=pass (run the Time Machine first)");
  if (a.tp_close_pcts && (a.tp_close_pcts.length !== tps.length || a.tp_close_pcts.reduce((x, y) => x + y, 0) > 100.0001)) errors.push("tp_close_pcts must have one value per TP and sum to at most 100");
  const active = botStore.plans.find((p) => p.symbol === sym && p.status === "active");
  if (active) errors.push(`an active plan already exists for ${sym} (${active.id}); cancel it first`);
  return { errors, sym, rr1, rr2, slPct };
}

// Long-poll: GET /bot/plans?since=N&wait=20 parks the request until a plan is sent/cancelled (instant delivery) or `wait` seconds pass.
// Without `wait` it answers immediately, exactly like before, so an old bot keeps working.
const planWaiters = [];
function notifyPlanWaiters() {
  for (const w of planWaiters.splice(0)) {
    clearTimeout(w.timer);
    w.res.json({ seq: botStore.seq, plans: botStore.plans.filter((p) => p.seq > w.since) });
  }
}
function botPlansHandler(req, res) {
  if (!botAuth(req)) return res.status(401).json({ error: "bad or missing x-bot-key" });
  const since = Number(req.query.since || 0);
  const plans = botStore.plans.filter((p) => p.seq > since);
  const wait = Math.min(25, Math.max(0, Number(req.query.wait) || 0));
  if (typeof kBotSeenAt !== "undefined") kBotSeenAt = Date.now();
  if (plans.length || !wait || since > botStore.seq) return res.json({ seq: botStore.seq, plans });   // since > seq = server restarted: answer now so the bot can resync
  const w = { res, since, timer: null };
  const drop = () => { clearTimeout(w.timer); const i = planWaiters.indexOf(w); if (i >= 0) planWaiters.splice(i, 1); };
  w.timer = setTimeout(() => { drop(); res.json({ seq: botStore.seq, plans: [] }); }, wait * 1000);
  res.on("close", drop);
  planWaiters.push(w);
}
app.get("/bot/plans", botPlansHandler);

app.post("/bot/status", (req, res) => {
  if (!botAuth(req)) return res.status(401).json({ error: "bad or missing x-bot-key" });
  const b = req.body || {};
  botStore.heartbeat = { at: Date.now(), live_enabled: !!b.live_enabled, paper_equity: b.paper_equity ?? null };
  if (b.plans && typeof b.plans === "object") botStore.status = b.plans;
  for (const ev of (Array.isArray(b.events) ? b.events : []).slice(-100)) botStore.events.push(ev);
  botStore.events = botStore.events.slice(-300);
  saveBot();
  res.json({ ok: true });
});

app.get("/bot/kline-jobs", botKlineJobsHandler);
app.post("/bot/kline-result", botKlineResultHandler);

app.get("/notify-test", async (req, res) => {
  if (!keyOk(req)) return res.status(401).json({ error: "bad or missing key" });
  res.json({ sent: await sendNotification("Gb server test", "Notification channel works. Real trade alerts will look like this.", 3) });
});

if (process.env.WATCH_AUTORUN === "true") {
  const everySec = Math.max(60, parseInt(process.env.WATCH_EVERY_SEC || "300", 10) || 300);
  setInterval(() => {
    if (cycleRunning) return;
    cycleRunning = true;
    runWatchCycle().catch((e) => console.error("watch cycle error:", e.message)).finally(() => { cycleRunning = false; });
  }, everySec * 1000);
  console.log(`Watcher autorun every ${everySec}s`);
}


// =====================================================================
// MCP ENDPOINT
// =====================================================================
app.all("/mcp", async (req, res) => {
  const server = new McpServer({ name: "Gemini-Binance-MCP", version: "3.5.0" }, { instructions: MY_STRATEGY_ON ? `${MY_STRATEGIES}\n\nHOW TO FIND TRADES: scan for candidate coins, then call my_strategy_data(symbol) for each one before judging it. analyze_coin and check_trade_setups use other logic and are only background information. Use risk_pct <= 1 in send_trade_plan.` : "Use at most 3 indicators from different categories (1 trend + 1 momentum + 1 volatility/S&R, volume as confirmation); see indicator_confluence in analyze_coin or the indicator_guide tool; compute missing indicators from raw candles and label them approximate. Pick the strategy that fits the market regime (see strategy_fit in analyze_coin or the strategy_guide tool); you may also design your own custom strategy (name, regime, trigger, entry, SL, TP, invalidation) and must test it with time_machine before sending a plan; skipping is valid when nothing fits. When analysing a coin, always check which chart pattern (flag, pennant, wedge, triangle, rectangle, double/triple top-bottom, head & shoulders, pullback type) is forming and name its status. Use the chart_pattern_guide tool or the pattern_playbook field of analyze_coin as a reminder of usual direction / entry / SL / target, but the cheat sheet is NOT proof: always calculate your own entry, SL (ATR + structure), targets and R:R." });

  // 1. Top movers by % (24h change OR last-N-candles change on chosen timeframe)
  server.tool(
    "scan_binance_top_movers",
    "Top movers ranked by % change (not by volume). rank_by='24h' uses 24h % change; rank_by='window' ranks by % change over the last N candles of the chosen interval (e.g. interval=5m, window_candles=12 = last hour). Each result includes a brief chart analysis (trend/sideways verdict, ADX, RSI, ATR%, nearest S/R, patterns). Use analyze_coin for full detail.",
    {
      limit: z.number().int().min(1).max(25).optional().describe("How many coins to return (default 10)"),
      interval: intervalSchema.optional().describe("Timeframe for candles/brief analysis (default 15m). Supports 1m,3m,5m,15m,30m,1h,2h,4h,6h,8h,12h,1d,3d,1w,1M"),
      direction: z.enum(["both", "gainers", "losers"]).optional().describe("both = biggest absolute move (default), gainers, or losers"),
      market: marketSchema.optional().describe("spot (default) or futures (USDT-M perpetuals)"),
      rank_by: z.enum(["24h", "window"]).optional().describe("24h = 24h % change (default). window = % change over last window_candles candles of `interval`"),
      window_candles: z.number().int().min(1).max(100).optional().describe("Only for rank_by=window. Default 12"),
      min_volume_usdt: z.number().optional().describe("Min 24h quote volume in USDT to avoid illiquid junk (default 10,000,000)"),
    },
    async ({ limit = 10, interval = "15m", direction = "both", market = "spot", rank_by = "24h", window_candles = 12, min_volume_usdt = 10000000 }) => {
      try {
        const { source, tickers } = await getTickers(market);
        const eligible = tickers.filter(
          (t) => t.symbol.endsWith("USDT") && !STABLE_BASES.has(t.symbol.slice(0, -4)) && t.quoteVol >= min_volume_usdt && Number.isFinite(t.pct)
        );
        if (!eligible.length) return textOut(`No USDT pairs pass the filter (min volume ${min_volume_usdt}). Lower min_volume_usdt.`);

        const dirOk = (v) => (direction === "gainers" ? v > 0 : direction === "losers" ? v < 0 : true);
        const cmp = (get) => (a, b) =>
          direction === "gainers" ? get(b) - get(a) : direction === "losers" ? get(a) - get(b) : Math.abs(get(b)) - Math.abs(get(a));

        let picked;
        if (rank_by === "24h") {
          const cand = eligible.filter((t) => dirOk(t.pct)).sort(cmp((t) => t.pct)).slice(0, limit);
          picked = (await mapLimit(cand, 5, async (t) => ({ t, k: await getKlines(t.symbol, interval, 150, market), windowPct: null }))).filter(Boolean);
        } else {
          const pool = [...eligible].sort((a, b) => b.quoteVol - a.quoteVol).slice(0, 40);
          const fetched = (await mapLimit(pool, 6, async (t) => ({ t, k: await getKlines(t.symbol, interval, 150, market) }))).filter(Boolean);
          for (const f of fetched) {
            const cs = f.k.candles;
            const idx = cs.length - 1 - window_candles;
            f.windowPct = idx >= 0 ? (lastOf(cs).c / cs[idx].c - 1) * 100 : null;
          }
          picked = fetched.filter((f) => f.windowPct !== null && dirOk(f.windowPct)).sort(cmp((f) => f.windowPct)).slice(0, limit);
        }

        const intervalMs = INTERVAL_MS[interval];
        const results = picked.map((f, k) => {
          let brief = null;
          try {
            brief = briefOf(analyzeCandles(f.k.candles, intervalMs));
          } catch (e) {
            brief = { error: e.message };
          }
          return {
            rank: k + 1,
            symbol: f.t.symbol,
            price: sig(f.t.last),
            change24hPercent: sig(f.t.pct, 4),
            ...(f.windowPct !== null ? { [`change_last_${window_candles}x${interval}_percent`]: sig(f.windowPct, 4) } : {}),
            volume24hUSDT: Math.round(f.t.quoteVol),
            brief,
          };
        });

        const out = {
          source, market, interval,
          ranking: rank_by === "24h" ? "24h % change" : `% change over last ${window_candles} x ${interval} candles (pool = top 40 by volume)`,
          direction, min_volume_usdt,
          eligible_pairs: eligible.length,
          results,
          next_step: "Call analyze_coin(symbol, interval) for full chart analysis of any of these.",
        };
        return textOut(JSON.stringify(out, null, 1));
      } catch (err) {
        return textOut(`Market Scanner Error: ${err.message}`);
      }
    }
  );

  // 1b. Chart pattern cheat sheet (reference only)
  server.tool(
    "chart_pattern_guide",
    "Cheat sheet of chart patterns (continuation: ascending/descending triangle, bull/bear flag, pennant, rectangle, wedge, symmetrical triangle; reversal: head & shoulders, inverse H&S, double/triple top and bottom, rising/falling wedge) with the usual direction, entry, stop-loss and measured target, plus the 3 pullback types (simple, complex, perfect). REFERENCE ONLY: it helps you remember what to look for; you must still compute your own entry / SL / targets / R:R. Optional 'pattern' filters by name.",
    { pattern: z.string().optional().describe("Optional pattern name filter, e.g. 'flag', 'wedge', 'double top'") },
    async ({ pattern }) => {
      const q = String(pattern || "").toLowerCase().trim();
      const list = q ? CHART_PATTERN_PLAYBOOK.filter((e) => e.key.includes(q) || e.match.some((m) => m.includes(q) || q.includes(m))) : CHART_PATTERN_PLAYBOOK;
      return textOut(JSON.stringify({
        disclaimer: CHART_PATTERN_DISCLAIMER,
        patterns: list.map((e) => ({ pattern: e.key, type: e.kind, usual_direction: e.dir, usual_entry: e.entry, usual_sl: e.sl, usual_target: e.target, watch_for: e.watch })),
        ...(q ? {} : { pullback_types: PULLBACK_TYPES }),
      }, null, 1));
    }
  );

  // 1d. Indicator guide (reference only)
  server.tool(
    "indicator_guide",
    "TradingView indicator guide: how to read the main indicators (EMA, SMA, Supertrend, Ichimoku, Parabolic SAR, RSI, MACD, Stochastic, ADX, CCI, Awesome Oscillator, VWAP, Anchored VWAP, Volume Profile, OBV, CMF/MFI, Bollinger, ATR, Keltner, Pivot Points, Auto Fib, UT Bot, SMC, Squeeze Momentum, WaveTrend, Sessions) plus the full directory of 110+ built-in indicators by category (moving averages, momentum, volume/money flow, volatility/channels, price action). REFERENCE ONLY: the golden rule is max 3 indicators, one per category (trend + momentum + volatility/S&R), with volume as confirmation. Optional 'name' filters by indicator name or category; set 'full_directory' true to include every built-in indicator.",
    { name: z.string().optional().describe("Optional filter, e.g. 'rsi', 'volume', 'volatility'"), full_directory: z.boolean().optional().describe("Include the 110+ built-in directory (default false: only the main usage list)") },
    async ({ name, full_directory }) => {
      const q = String(name || "").toLowerCase().trim();
      const f = (e) => !q || e.name.toLowerCase().includes(q) || e.cat.toLowerCase().includes(q) || e.use.toLowerCase().includes(q);
      return textOut(JSON.stringify({
        main_usage: INDICATOR_USAGE.filter(f),
        ...(full_directory || q ? { built_in_directory: INDICATOR_DIR.filter(f) } : {}),
        golden_rule: INDICATOR_GOLDEN_RULE,
        compute_rule: INDICATOR_COMPUTE_RULE,
        server_computes: "EMA20/50/200, RSI, MACD, ADX, Bollinger, ATR, Supertrend, StochRSI, session VWAP, volume profile, Fibonacci, RSI divergence, S/R, patterns, BOS/CHoCH, FVG, liquidity",
      }, null, 1));
    }
  );

  server.tool(
    "my_strategy_data",
    "REQUIRED before judging any trade: the user's strategies (S1 15m sweep + 1m entry, S2 5m EMA squeeze, S3 Gautam 1D levels + 1m, S4 1H bias + 5m sweep/MSS, S6 Hilega Milega, S7 EMA21 scalp, S5 buy/sell volume + order flow) together with the 1D / 1H / 15m / 5m / 1m data they need for one coin.",
    { symbol: z.string().describe("Coin name or pair, e.g. ZEC, ZECUSDT"), market: marketSchema.optional().describe("spot (default) or futures") },
    async ({ symbol, market = "spot" }) => {
      try {
        return textOut(`${MY_STRATEGIES}\n\n${await myStrategyData(normalizeSymbol(symbol), market)}`);
      } catch (err) {
        return textOut(`Strategy Data Error: ${err.message}`);
      }
    }
  );

  server.tool(
    "s5_volume_flow",
    "S5: will a resistance/support level break? Uses buy/sell volume (Pine estimate + real taker volume), live market orders, order book limit orders/walls, past-data break statistics and rough targets.",
    {
      symbol: z.string().describe("Coin name or pair, e.g. ZEC, ZECUSDT"),
      level: z.number().positive().optional().describe("Price level to test (default: nearest 5m swing)"),
      side: z.enum(["resistance", "support"]).optional().describe("Default resistance"),
      market: marketSchema.optional().describe("spot (default) or futures"),
    },
    async ({ symbol, level, side = "resistance", market = "spot" }) => {
      try {
        return textOut(await s5Data(normalizeSymbol(symbol), market, level, side));
      } catch (err) {
        return textOut(`S5 Error: ${err.message}`);
      }
    }
  );

  // 1c. Strategy guide (reference only)
  server.tool(
    "strategy_guide",
    "TradingView strategy guide: the 20 official built-in strategies (BarUpDn, Bollinger Bands, Channel BreakOut, Consecutive Up/Down, Inside Bar, Keltner, MACD, Momentum, Outside Bar, Parabolic SAR, Pivot Extension/Reversal, Price Channel, RSI, Stochastic Slow, Supertrend, Technical Ratings, Volty Expan Close, ...) plus community setups (UT Bot, EMA Ribbon, ORB, SMC FVG+BOS, Chandelier Exit) with how each works, which market regime it fits and when to avoid it. REFERENCE ONLY. Claude, Gemini and DeepSeek may also build their OWN custom strategy: define name, regime, trigger on closed candles, entry, SL, TP, invalidation, and test it with time_machine before sending a plan. Optional 'name' filters by strategy name or category.",
    { name: z.string().optional().describe("Optional filter, e.g. 'supertrend', 'breakout', 'oscillator'") },
    async ({ name }) => {
      if (MY_STRATEGY_ON) return textOut(MY_STRATEGIES);
      const q = String(name || "").toLowerCase().trim();
      const list = q ? STRATEGY_PLAYBOOK.filter((e) => e.key.toLowerCase().includes(q) || e.cat.toLowerCase().includes(q)) : STRATEGY_PLAYBOOK;
      return textOut(JSON.stringify({ strategies: list, backtest_warning: STRATEGY_BACKTEST_WARNING, build_your_own: STRATEGY_BUILD_RULES }, null, 1));
    }
  );

  // 2. Full analysis of one coin on any timeframe
  server.tool(
    "analyze_coin",
    "Fetch candles for ONE coin (name like 'ZEC', 'zecusdt', 'BTC/USDT') on ANY timeframe and compute: trend/bias, sideways detector (with range bounds), ATR + volatility regime, volume spikes, EMA20/50/200, RSI, MACD, ADX, Bollinger, support/resistance clusters, swing structure, fibonacci, RSI divergence, candlestick patterns (last 5 candles), chart patterns (double/triple top-bottom, H&S, triangles, wedges, channels, range, flags/pennants, broadening), auto trendlines (support/resistance line with touches, current value, broken/intact), liquidity (equal highs/lows, untaken swing pools, recent sweeps), market structure (BOS / CHoCH events and the levels that would trigger the next one), fair value gaps, Supertrend, StochRSI, session VWAP and volume profile (POC/value area). Chart patterns are heuristic. Also returns raw OHLCV candles so you can inspect the chart yourself.",
    {
      symbol: z.string().describe("Coin name or pair, e.g. ZEC, ZECUSDT, btc/usdt"),
      interval: intervalSchema.optional().describe("Timeframe (default 15m): 1m,3m,5m,15m,30m,1h,2h,4h,6h,8h,12h,1d,3d,1w,1M"),
      candles: z.number().int().min(50).max(1000).optional().describe("How many candles to fetch & analyze (default 300; use >=210 so EMA200 works)"),
      market: marketSchema.optional().describe("spot (default) or futures"),
      show_candles: z.number().int().min(0).max(1000).optional().describe("How many of the latest raw candles to return as CSV (default 150, 0 = none)"),
    },
    async ({ symbol, interval = "15m", candles = 300, market = "spot", show_candles = 150 }) => {
      try {
        const sym = normalizeSymbol(symbol);
        const intervalMs = INTERVAL_MS[interval];
        const [{ source, candles: all }, ticker] = await Promise.all([getKlines(sym, interval, candles, market), getTicker(sym, market)]);
        const analysis = analyzeCandles(all, intervalMs);
        const head = {
          symbol: sym, interval, market, data_source: source,
          ticker_24h: ticker ? { change_pct: sig(ticker.pct, 4), high: sig(ticker.high), low: sig(ticker.low), quote_volume_usdt: Math.round(ticker.quoteVol) } : null,
          ...analysis,
        };
        const pbk = playbookForDetected(analysis.chart_patterns);
        head.strategy_fit = MY_STRATEGY_ON ? "Use only the user strategies: call my_strategy_data(symbol)." : suggestStrategies(analysis);
        head.jhunjhunwala_bb = jbbScan(all.filter((c) => c.t + intervalMs <= Date.now()), intervalMs);
        head.liquidity_sr = lsMap(all.filter((c) => c.t + intervalMs <= Date.now()));
        head.indicator_confluence = indicatorConfluence(analysis);
        if (pbk.length) { head.pattern_playbook = pbk; head.pattern_playbook_note = CHART_PATTERN_DISCLAIMER; }
        const content = [{ type: "text", text: JSON.stringify(head, null, 1) }];
        if (show_candles > 0) {
          const slice = all.slice(-show_candles);
          content.push({ type: "text", text: `RAW CANDLES (${slice.length}, oldest -> newest, UTC)\n${toCsv(slice, intervalMs)}` });
        }
        return { content };
      } catch (err) {
        return textOut(`Analyze Error: ${err.message}`);
      }
    }
  );

  // 3. Gemini analyses the SAME raw candles independently (cross-check)
  server.tool(
    "ask_gemini_about_coin",
    "Server fetches raw candles for a coin/timeframe and sends them to Gemini, which must calculate everything itself (ATR, volatility, support/resistance, candle patterns, chart patterns, sideways vs trending) and give a trade plan. By default Gemini does NOT see this server's own calculations (independent second opinion). A short server-side summary is appended after Gemini's answer for comparison.",
    {
      symbol: z.string().describe("Coin name or pair, e.g. ZEC, ZECUSDT"),
      interval: intervalSchema.optional().describe("Timeframe (default 15m)"),
      candles: z.number().int().min(50).max(1000).optional().describe("Candles sent to Gemini (default 300)"),
      market: marketSchema.optional().describe("spot (default) or futures"),
      question: z.string().optional().describe("Extra question/instruction for Gemini (e.g. 'only scalp setups', 'I hold a long from 710')"),
      share_analysis: z.boolean().optional().describe("true = also give Gemini the server's computed analysis and ask it to point out disagreements (default false = independent)"),
    },
    async ({ symbol, interval = "15m", candles = 300, market = "spot", question, share_analysis = false }) => {
      try {
        const sym = normalizeSymbol(symbol);
        const intervalMs = INTERVAL_MS[interval];
        const [{ source, candles: all }, ticker] = await Promise.all([getKlines(sym, interval, candles, market), getTicker(sym, market)]);
        const analysis = analyzeCandles(all, intervalMs);
        const csv = toCsv(all, intervalMs);

        let prompt = buildCoinPrompt({ sym, market, interval, source, all, ticker, csv, question, share_analysis, analysis });
        if (MY_STRATEGY_ON) prompt += `\n\n${await myStrategyDataSafe(sym, market)}`;

        const gemini = await callGemini(prompt, 0.3);
        const a = analysis;
        const footer = serverFooter(a);
        return {
          content: [
            { type: "text", text: `GEMINI ANALYSIS (${sym} ${interval}, ${all.length} candles, independent=${!share_analysis}):\n\n${gemini}` },
            { type: "text", text: JSON.stringify(footer, null, 1) },
          ],
        };
      } catch (err) {
        return textOut(`Gemini Coin Analysis Error: ${err.message}`);
      }
    }
  );

  // 4. Read-Only Binance Account Balance Check (unchanged)
  server.tool(
    "get_binance_balance",
    "Check available balances in Binance Spot wallet using Read-Only API key",
    {},
    async () => {
      try {
        const { data } = await binanceSignedGet("/api/v3/account");

        const balances = (data.balances || []).filter((b) => parseFloat(b.free) > 0 || parseFloat(b.locked) > 0);
        return textOut(JSON.stringify(balances, null, 2));
      } catch (err) {
        return textOut(`Binance Account Error: ${err.message}`);
      }
    }
  );

  // 5. Free-form Gemini reasoning (unchanged behaviour)
  server.tool(
    "ask_gemini",
    "Ask Google Gemini for market structure analysis, SL/TP levels, and debate with Claude",
    { prompt: z.string().describe("Market data and Claude's arguments for Gemini to analyze") },
    async ({ prompt }) => {
      try {
        return textOut(await callGemini(prompt, 0.4));
      } catch (err) {
        return textOut(err.message.startsWith("Gemini API Error") || err.message.startsWith("GEMINI_API_KEY") ? `Error: ${err.message}` : `Gemini Server Error: ${err.message}`);
      }
    }
  );

  // 3b. DeepSeek V3-0324 analyses the SAME raw candles independently (second cross-check)
  server.tool(
    "ask_deepseek_about_coin",
    `Same as ask_gemini_about_coin but the independent analyst is ${DEEPSEEK_LABEL} (via OpenRouter). Server fetches raw candles, DeepSeek calculates everything itself and gives a trade plan. A short server-side summary is appended for comparison.`,
    {
      symbol: z.string().describe("Coin name or pair, e.g. ZEC, ZECUSDT"),
      interval: intervalSchema.optional().describe("Timeframe (default 15m)"),
      candles: z.number().int().min(50).max(1000).optional().describe("Candles sent to DeepSeek (default 300)"),
      market: marketSchema.optional().describe("spot (default) or futures"),
      question: z.string().optional().describe("Extra question/instruction for DeepSeek"),
      share_analysis: z.boolean().optional().describe("true = also give DeepSeek the server's computed analysis and ask it to point out disagreements (default false = independent)"),
    },
    async ({ symbol, interval = "15m", candles = 300, market = "spot", question, share_analysis = false }) => {
      try {
        const sym = normalizeSymbol(symbol);
        const intervalMs = INTERVAL_MS[interval];
        const [{ source, candles: all }, ticker] = await Promise.all([getKlines(sym, interval, candles, market), getTicker(sym, market)]);
        const analysis = analyzeCandles(all, intervalMs);
        const csv = toCsv(all, intervalMs);
        let prompt = buildCoinPrompt({ sym, market, interval, source, all, ticker, csv, question, share_analysis, analysis });
        if (MY_STRATEGY_ON) prompt += `\n\n${await myStrategyDataSafe(sym, market)}`;
        const answer = await callDeepSeek(prompt, 0.3);
        return {
          content: [
            { type: "text", text: `${DEEPSEEK_LABEL.toUpperCase()} ANALYSIS (${sym} ${interval}, ${all.length} candles, independent=${!share_analysis}):\n\n${answer}` },
            { type: "text", text: JSON.stringify(serverFooter(analysis), null, 1) },
          ],
        };
      } catch (err) {
        return textOut(`DeepSeek Coin Analysis Error: ${err.message}`);
      }
    }
  );

  // 5b. Free-form DeepSeek reasoning
  server.tool(
    "ask_deepseek",
    `Ask ${DEEPSEEK_LABEL} (via OpenRouter) for market structure analysis, SL/TP levels, and to debate with Claude and Gemini`,
    { prompt: z.string().describe("Market data and arguments for DeepSeek to analyze") },
    async ({ prompt }) => {
      try {
        return textOut(await callDeepSeek(prompt, 0.4));
      } catch (err) {
        return textOut(err.message.startsWith("DeepSeek API Error") || err.message.startsWith("OPENROUTER_API_KEY") ? `Error: ${err.message}` : `DeepSeek Server Error: ${err.message}`);
      }
    }
  );

  // 6. Rule-based setup check (same engine as the background watcher, no notification)
  server.tool(
    "check_trade_setups",
    "Run the rule-based trade-setup engine (the same one the background watcher uses) on coins/timeframes right now. Returns a signal (direction, entry, SL, TP1/TP2, R:R, reasons) or the reason there is none. Does NOT send notifications. symbols/intervals default to WATCH_SYMBOLS / WATCH_INTERVALS.",
    {
      symbols: z.array(z.string()).optional().describe("e.g. ['ZEC','BTC']"),
      intervals: z.array(intervalSchema).optional().describe("e.g. ['5m','15m']"),
      market: marketSchema.optional().describe("spot or futures (default WATCH_MARKET or spot)"),
    },
    async ({ symbols, intervals, market }) => {
      try {
        const cfg = watchConfig();
        const syms = (symbols && symbols.length ? symbols.map(normalizeSymbol) : cfg.symbols);
        if (!syms.length) return textOut("Give symbols, or set WATCH_SYMBOLS on the server.");
        const ivs = intervals && intervals.length ? intervals : cfg.intervals;
        const mk = market || cfg.market;
        const pairs = [];
        for (const s of syms) for (const iv of ivs) pairs.push({ s, iv });
        pairs.splice(20);
        const res = await mapLimit(pairs, 5, async ({ s, iv }) => {
          try {
            const { candles } = await getKlines(s, iv, 300, mk);
            const a = analyzeCandles(candles, INTERVAL_MS[iv]);
            const ev = await applyJbb(evaluateSetup(a, { ...cfg, symbol: s, market: mk }), a, candles, s, iv, mk, { ...cfg, symbol: s, market: mk });
            if (ev.signal && ev.signal.direction === "long" && s !== "BTCUSDT") {
              const bg = await btcGuard(mk);
              if (bg.block) { ev.signal = { ...ev.signal, pass: false, blocked_by_btc_filter: bg.reason }; }
              else ev.signal = { ...ev.signal, btc_filter: bg.reason };
            }
            const brief = (x) => ({ score: x.score, rejected: x.rejected });
            return {
              symbol: s, interval: iv, regime: a.sideways.verdict, last_closed_candle: a.meta.last_closed_candle,
              signal: ev.signal ? { ...ev.signal } : null,
              jhunjhunwala: ev.jbb || null,
              long: brief(ev.long), short: brief(ev.short),
            };
          } catch (e) {
            return { symbol: s, interval: iv, error: e.message };
          }
        });
        return textOut(JSON.stringify({ market: mk, min_score: cfg.minScore, results: res.filter(Boolean) }, null, 1));
      } catch (err) {
        return textOut(`Setup Check Error: ${err.message}`);
      }
    }
  );

  // 7. Re-verify ANY trade plan (yours or another AI's) against live data + the precautions
  server.tool(
    "validate_trade_plan",
    "Re-verify a LONG or SHORT trade plan (spot or futures) against live data and the mandatory precautions: SL >= 1.5 ATR (2 ATR in high volatility), SL NOT sitting on/just behind a multi-touch S/R cluster (needs >= 0.75 ATR beyond it), TP distances in real ATR multiples, R:R recomputed from the entry mid, RSI/24h-move overextension, EMA20/50 + VWAP alignment, strong-sideways and post-spike guards, relative volume, BTC filter (longs), and position size for 2% risk INCLUDING fees. Use it on every plan before trusting it.",
    {
      symbol: z.string().describe("e.g. TRUMP, LTCUSDT"),
      direction: z.enum(["long", "short"]).optional().describe("Default long"),
      entry_low: z.number().describe("Lower end of the entry zone (or the single entry)"),
      entry_high: z.number().optional().describe("Upper end of the entry zone (default = entry_low)"),
      sl: z.number(), tp1: z.number(), tp2: z.number(),
      interval: intervalSchema.optional().describe("Default 1h"),
      market: marketSchema.optional().describe("Default spot (shorts need futures)"),
      account_usdt: z.number().optional().describe("Account size in USDT for position sizing"),
      risk_pct: z.number().optional().describe("Risk per trade in % (default 1 with the user strategies, else 2)"),
      fee_pct: z.number().optional().describe("Round-trip fee in % of notional used for sizing (default 0.2 spot / 0.1 futures)"),
    },
    async ({ symbol, direction = "long", entry_low, entry_high, sl, tp1, tp2, interval = "1h", market = "spot", account_usdt, risk_pct = MY_STRATEGY_ON ? 1 : 2, fee_pct }) => {
      try {
        const L = direction === "long", sgn = L ? 1 : -1;
        const sym = normalizeSymbol(symbol);
        const cfg = watchConfig();
        const [{ candles }, ticker] = await Promise.all([getKlines(sym, interval, 300, market), getTicker(sym, market)]);
        const a = analyzeCandles(candles, INTERVAL_MS[interval]);
        const A = a.volatility.atr14, price = a.meta.current_price;
        const hiE = entry_high ?? entry_low;
        const entry = (entry_low + hiE) / 2;
        const risk = L ? entry - sl : sl - entry;
        const issues = [], notes = [];
        if (!L && market !== "futures") notes.push("Shorts need the futures market - set market=futures.");
        if (!(risk > 0)) issues.push(`SL must be ${L ? "below" : "above"} entry for a ${direction}.`);
        const pctile = a.volatility.atr_percentile_last100;
        const minMult = pctile !== null && pctile !== undefined && pctile >= cfg.highVolPctile ? cfg.minSlAtrHighVol : cfg.minSlAtr;
        const slAtr = risk / A, tp1Atr = (sgn * (tp1 - entry)) / A, tp2Atr = (sgn * (tp2 - entry)) / A;
        if (tp1Atr <= 0 || tp2Atr <= 0) issues.push(`TP1/TP2 must be ${L ? "above" : "below"} entry for a ${direction}.`);
        if (risk > 0 && slAtr < minMult) issues.push(`P4: SL is ${slAtr.toFixed(2)} ATR away, need >= ${minMult} ATR (ATR percentile ${pctile}).`);
        if (tp1Atr > cfg.maxTp1Atr) issues.push(`P5: TP1 is ${tp1Atr.toFixed(1)} ATR away (max ${cfg.maxTp1Atr}).`);
        if (tp2Atr > cfg.maxTp2Atr) issues.push(`P5: TP2 is ${tp2Atr.toFixed(1)} ATR away (max ${cfg.maxTp2Atr}).`);
        const oppLv = []
          .concat(
            ((L ? a.support_resistance.resistances : a.support_resistance.supports) || []).map((x) => x.level),
            ((L ? a.liquidity?.buy_side_pools_above : a.liquidity?.sell_side_pools_below) || []).map((x) => x.level)
          )
          .filter((v) => (L ? v > entry : v < entry))
          .sort((x, y) => (L ? x - y : y - x));
        if (oppLv.length && (L ? tp1 > oppLv[0] : tp1 < oppLv[0])) issues.push(`P5: TP1 ${tp1} is beyond the nearest ${L ? "resistance" : "support"}/liquidity pool ${oppLv[0]}.`);
        const rsiV = a.indicators.rsi14;
        if (rsiV !== null && rsiV !== undefined && (L ? rsiV > cfg.maxRsi : rsiV < 100 - cfg.maxRsi)) issues.push(`P6: RSI ${rsiV} ${L ? ">" : "<"} ${L ? cfg.maxRsi : 100 - cfg.maxRsi} - do not chase.`);
        if (ticker && Math.abs(ticker.pct) > 30) issues.push(`P6: 24h move ${sig(ticker.pct, 4)}% - overextended.`);
        if (L ? price > hiE + 0.5 * A : price < entry_low - 0.5 * A) notes.push(`Price ${price} is already > 0.5 ATR ${L ? "above" : "below"} the entry zone: a limit entry may never fill (set an expiry / breakout trigger).`);
        const relVol = a.volume.rel_volume_last;
        if (relVol !== null && relVol < 0.3) issues.push(`P8: relative volume ${relVol} < 0.3 - reject.`);
        // fresh BOS/CHoCH in the trade direction (needed so the counter-trend guard does not block real reversals)
        const wantBias = L ? "bullish" : "bearish";
        const ev0 = a.market_structure && a.market_structure.recent_events && a.market_structure.recent_events[0];
        const freshChoch = !!(ev0 && ev0.type === "CHoCH" && ev0.direction === wantBias && ev0.candles_ago <= 3);
        const freshBos = !!(ev0 && ev0.type === "BOS" && ev0.direction === wantBias && ev0.candles_ago <= 2);
        const pc = precautionCheck(a, direction, { ...cfg, symbol: sym, market }, { freshBos, freshChoch });
        if (pc) (/^(no confirmation|price already ran|spike candle|Bollinger squeeze)/.test(pc) ? notes : issues).push(`Engine precaution: ${pc}`);
        if (a.indicators.price_vs_ema20 === (L ? "below" : "above")) issues.push(`P2: price ${L ? "below" : "above"} EMA20.`);
        if (a.extra_indicators?.session_vwap?.price_vs_vwap === (L ? "below" : "above")) issues.push(`P2: price ${L ? "below" : "above"} session VWAP.`);
        // P13: stop placement - never on / just behind a multi-touch S/R cluster (EDEN short + PEPE long were both swept there)
        const sc = slClusterCheck(a, direction, entry, sl, cfg);
        if (sc) issues.push(`P13: ${sc}`);
        const bg = L && sym !== "BTCUSDT" ? await btcGuard(market) : { block: false, reason: L ? "n/a (BTC itself)" : "n/a (short plan)" };
        if (bg.block) issues.push(`P12: ${bg.reason}`);
        const out = {
          symbol: sym, direction, interval, market, price, entry_mid: sig(entry), ok: issues.length === 0, issues, notes,
          math: { risk_per_unit: sig(risk), rr_tp1: sig((sgn * (tp1 - entry)) / risk, 3), rr_tp2: sig((sgn * (tp2 - entry)) / risk, 3), atr14: sig(A), sl_atr: sig(slAtr, 3), tp1_atr: sig(tp1Atr, 3), tp2_atr: sig(tp2Atr, 3), atr_percentile: pctile },
          btc_filter: bg.reason,
        };
        if (account_usdt && risk > 0) {
          const fee = (fee_pct ?? (market === "futures" ? 0.1 : 0.2)) / 100;
          const riskUsd = (account_usdt * risk_pct) / 100;
          let qty = riskUsd / (risk + entry * fee); // fees are part of the 2% budget
          const capped = market !== "futures" && qty * entry > account_usdt;
          if (capped) qty = account_usdt / entry;
          out.position = {
            risk_usd_target: sig(riskUsd, 4), quantity: sig(qty, 6), position_value_usdt: sig(qty * entry, 6),
            notional_x_account: sig((qty * entry) / account_usdt, 3), capped_by_capital: capped,
            real_risk_usd_incl_fees: sig(qty * (risk + entry * fee), 4), fee_pct_roundtrip: sig(fee * 100, 3),
          };
        }
        return textOut(JSON.stringify(out, null, 1));
      } catch (err) {
        return textOut(`Validate Error: ${err.message}`);
      }
    }
  );

  // ---------- TIME MACHINE ----------
  const planFields = {
    symbol: z.string().describe("e.g. ZEC, ZECUSDT, BTC/USDT"),
    interval: intervalSchema.optional().describe("Timeframe of the plan (default 15m). The replay walks candles of this size."),
    market: marketSchema.optional().describe("spot (default) or futures"),
    direction: z.enum(["long", "short"]).optional().describe("Inferred from tp1 vs entry if omitted"),
    entry: z.number().optional().describe("Entry price (default = last closed candle close)"),
    sl: z.number().optional().describe("Stop shown to the trader (the soft close-stop if sl_hard is also given). Omit sl and tp1 to replay the engine's own current signal"),
    sl_hard: z.number().optional().describe("Exchange hard stop beyond sl. If given, sl is treated as a soft stop that only triggers on a candle CLOSE beyond it"),
    tp1: z.number().optional().describe("First target - 50% of the position closes here"),
    tp2: z.number().optional().describe("Second target for the other 50% (default = tp1, i.e. everything exits at tp1)"),
  };
  const tmOptions = {
    replays: z.number().int().min(500).max(50000).optional().describe("Simulated futures (default 10000)"),
    horizon_candles: z.number().int().min(4).max(500).optional().describe("How many candles ahead to replay (default 48). 'neither' = still open after this many candles"),
    seed: z.number().int().optional().describe("Random seed (default 19). Same plan + same candles + same seed = same numbers"),
    fee_pct: z.number().optional().describe("Round-trip taker fee in % of notional (default 0.2 spot / 0.1 futures)"),
    history: z.boolean().optional().describe("Also run the real-history checks (default true)"),
    move_to_breakeven: z.boolean().optional().describe("Move the stop to entry after TP1 (default true)"),
    vol_adjust: z.boolean().optional().describe("Rescale sampled candles to the coin's CURRENT volatility (default true)"),
  };

  server.tool(
    "time_machine",
    "Replay ONE trade plan before risking money. Rebuilds the next N candles thousands of times from the coin's OWN past candles (same UTC hour of day, scaled to current volatility) and walks your entry/stop/targets bar by bar, then re-runs the plan's ATR distances and the engine's own past signals on the real candles. Returns the odds of TP1 first / stop first / neither, price percentiles at the end, average R after fees, the history, and one honest verdict. A candle that touches both stop and target counts as the stop. It is a simulation from recent candles, NOT a prediction. Use it on a plan from Claude, Gemini, DeepSeek or the engine (omit sl and tp1 to replay the engine's own signal).",
    { ...planFields, ...tmOptions },
    async (args) => {
      try {
        const r = await runTimeMachine(args);
        return textOut(JSON.stringify(tmPublic(r), null, 1));
      } catch (err) {
        return textOut(`Time Machine Error: ${err.message}`);
      }
    }
  );

  const pickSchema = z.object({
    symbol: z.string(),
    direction: z.enum(["long", "short"]),
    interval: intervalSchema.optional(),
    entry: z.number().optional(), sl: z.number().optional(), sl_hard: z.number().optional(), tp1: z.number().optional(), tp2: z.number().optional(),
  });
  server.tool(
    "time_machine_compare",
    "Run the Time Machine on the coins picked by Claude and by Gemini (and optionally DeepSeek), then rank them. Pass each AI's picks with its own entry/sl/tp1/tp2 (leave levels out to use the engine's signal for that coin). Output tiers: A_HIGH = 2+ AIs agree on direction AND the replay does not argue against it; B_MEDIUM; C_* = weak or conflicting; D_DISAGREE = AIs disagree on direction (skip); E_NO_RESULT. Use this to filter the AIs' picks down to the ones that survive replay - tiers are a filter, not a promise.",
    {
      claude_picks: z.array(pickSchema).max(10).optional().describe("Coins Claude picked, with Claude's levels"),
      gemini_picks: z.array(pickSchema).max(10).optional().describe("Coins Gemini picked, with Gemini's levels"),
      deepseek_picks: z.array(pickSchema).max(10).optional().describe("Coins DeepSeek picked (optional third opinion)"),
      market: marketSchema.optional(),
      interval: intervalSchema.optional().describe("Default timeframe for picks that do not set one (default 15m)"),
      replays: z.number().int().min(500).max(20000).optional().describe("Default 5000 per plan"),
      horizon_candles: z.number().int().min(4).max(500).optional(),
      seed: z.number().int().optional(),
      history: z.boolean().optional(),
      fee_pct: z.number().optional(),
    },
    async (args) => {
      try {
        return textOut(JSON.stringify(await runTimeMachineCompare(args), null, 1));
      } catch (err) {
        return textOut(`Time Machine Compare Error: ${err.message}`);
      }
    }
  );

  const tradePlanSchema = {
    symbol: z.string().describe("USDT-M futures symbol, e.g. ICNTUSDT"),
    direction: z.enum(["long", "short"]),
    timeframe: intervalSchema.optional().describe("Candle timeframe for trigger/volume checks (default 5m)"),
    trigger_type: z.enum(["none", "close_above", "close_below", "reject"]).optional().describe("none = just wait for price to enter the entry zone. close_above/close_below = a candle must CLOSE beyond trigger_level first. reject = a candle touches touch_level and closes back as a rejection candle, then the next candle breaks its extreme (entry and SL come from that candle; entry_low/high and sl are estimates)"),
    touch_level: z.number().optional().describe("Support (long) or resistance (short) for trigger_type reject"),
    trail: z.enum(["bb_mid", "off"]).optional().describe("bb_mid = ignore TPs, trail SL on 20 SMA. off = fixed TP levels"),
    trigger_level: z.number().optional(),
    min_rel_volume: z.number().min(0).max(20).optional().describe("Trigger candle volume must be at least this multiple of the previous 20-candle average (0 = ignore)"),
    entry_low: z.number(), entry_high: z.number(),
    sl: z.number().describe("Hard stop loss price"),
    tp1: z.number(), tp2: z.number().optional(), tp3: z.number().optional(),
    tp_close_pcts: z.array(z.number().min(0).max(100)).max(3).optional().describe("Percent of the position to close at each TP (default 50/50 or 50/30/20). SL moves to breakeven after TP1"),
    cancel_level: z.number().optional().describe("Before entry: cancel the plan if a candle closes beyond this level against the trade"),
    exit_level: z.number().optional().describe("After entry: close the trade if a candle closes beyond this level against the trade (invalidation)"),
    risk_pct: z.number().min(0.1).max(2).optional().describe("Max loss at SL including fees as % of equity (hard max 2, default 2)"),
    leverage: z.number().int().min(1).max(20).optional().describe("Requested leverage (the bot clamps it to its own MAX_LEVERAGE)"),
    mode: z.enum(["paper", "live", "both"]).optional().describe("Default paper. live/both require tm_verdict=pass"),
    tm_verdict: z.enum(["pass", "fail", "not_run"]).optional().describe("Time Machine gate result for this exact plan"),
    expires_minutes: z.number().int().min(5).max(1440).optional().describe("Plan expires if not entered by then (default 240)"),
    notes: z.string().max(1500).optional().describe("Council summary: Claude + Gemini view, caveats"),
  };
  server.tool(
    "server_status",
    "Health of this MCP server's Binance data layer: which routes (direct/relay) are paused and why, request-weight use, websocket ticker status (open/reconnecting, symbols), cache, and the last 15 errors. Use it when scan/analyze falls back to Bybit or data looks stale.",
    {},
    async () => {
      try {
        return textOut(JSON.stringify(buildBinanceStatus(), null, 1));
      } catch (err) {
        return textOut(`server_status Error: ${err.message}`);
      }
    }
  );

  server.tool(
    "send_trade_plan",
    "Send ONE final trade plan to the user's Termux trading bot. The bot streams Binance ticks and executes exactly this plan (trigger, entry zone, SL, TP1-3, breakeven after TP1, cancel/invalidation levels, expiry) in paper and/or live mode. Only send after the council (Claude + Gemini) agreed, and only with the user's explicit yes in this chat. The server rejects plans that break the rules (risk > 2%, TP1 RR below minimum, bad level order, live without a Time Machine pass).",
    tradePlanSchema,
    async (args) => {
      try {
        if (!BOT_KEY) return textOut("BOT_KEY env var is not set on this server, so the bot relay is disabled.");
        const { errors, sym, rr1, rr2, slPct } = validateTradePlan(args);
        if (errors.length) return textOut("Plan REJECTED, nothing sent:\n- " + errors.join("\n- "));
        const id = `${sym}-${Date.now().toString(36)}`;
        const plan = {
          ...args, id, symbol: sym, seq: ++botStore.seq, status: "active", created_at: Date.now(),
          timeframe: args.timeframe || "5m", trail: args.trail || (args.trigger_type === "reject" ? "off" : "bb_mid"), trigger_type: args.trigger_type || "none", min_rel_volume: args.min_rel_volume ?? 0,
          risk_pct: args.risk_pct ?? (MY_STRATEGY_ON ? 1 : 2), leverage: args.leverage ?? 3, mode: args.mode || "paper", tm_verdict: args.tm_verdict || "not_run",
          expires_at: Date.now() + (args.expires_minutes ?? 240) * 60000, rr1: Number(rr1.toFixed(2)), rr2: rr2 == null ? null : Number(rr2.toFixed(2)), sl_pct: Number(slPct.toFixed(2)),
        };
        botStore.plans.push(plan);
        botStore.plans = botStore.plans.slice(-60);
        saveBot();
        notifyPlanWaiters();
        const hb = botStore.heartbeat;
        const alive = hb && Date.now() - hb.at < 90000;
        return textOut(JSON.stringify({ sent: true, plan_id: id, mode: plan.mode, rr_tp1: plan.rr1, sl_pct: plan.sl_pct, expires_in_min: args.expires_minutes ?? 240,
          bot_online: !!alive, note: alive ? "Bot is online and will pick this up within seconds (instantly with the long-poll bot, else within ~15s)." : "Bot has not reported in the last 90s. The plan is stored; the bot will pick it up when it polls." }, null, 1));
      } catch (err) {
        return textOut(`send_trade_plan Error: ${err.message}`);
      }
    }
  );

  server.tool(
    "get_bot_status",
    "Status of the user's Termux trading bot: online/offline, paper equity, each plan's state (WAIT_TRIGGER, WAIT_ENTRY, OPEN, DONE, CANCELLED, EXPIRED) with paper/live trade state, and the latest bot events (entries, TPs, SL, breakeven, cancels). Use it to answer 'did TP or SL hit'.",
    { plan_id: z.string().optional(), events: z.number().int().min(1).max(100).optional() },
    async ({ plan_id, events = 20 }) => {
      try {
        const hb = botStore.heartbeat;
        const plans = botStore.plans.filter((p) => !plan_id || p.id === plan_id).slice(-10).map((p) => ({
          id: p.id, symbol: p.symbol, direction: p.direction, mode: p.mode, server_status: p.status, bot: botStore.status?.[p.id] || "not reported yet",
          zone: [p.entry_low, p.entry_high], sl: p.sl, tp: [p.tp1, p.tp2, p.tp3].filter((x) => x != null), trail: p.trail, trigger: p.trigger_type === "none" ? "none" : p.trigger_type === "reject" ? `reject at ${p.touch_level}` : `${p.trigger_type} ${p.trigger_level} vol>=${p.min_rel_volume}x`,
        }));
        const evs = botStore.events.filter((e) => !plan_id || e.plan === plan_id).slice(-events).map((e) => `${new Date(e.t).toISOString().slice(11, 19)}Z ${e.plan} ${e.mode} ${e.type}: ${e.msg}`);
        return textOut(JSON.stringify({ bot_online: !!hb && Date.now() - hb.at < 90000, last_seen_sec_ago: hb ? Math.round((Date.now() - hb.at) / 1000) : null, live_enabled: hb?.live_enabled ?? null, paper_equity: hb?.paper_equity ?? null, plans, recent_events: evs }, null, 1));
      } catch (err) {
        return textOut(`get_bot_status Error: ${err.message}`);
      }
    }
  );

  server.tool(
    "cancel_trade_plan",
    "Cancel a trade plan on the bot. Pending plans are cancelled. If close_position is true, an already open position of that plan is also closed at market.",
    { plan_id: z.string(), close_position: z.boolean().optional() },
    async ({ plan_id, close_position = false }) => {
      try {
        const p = botStore.plans.find((x) => x.id === plan_id);
        if (!p) return textOut(`No plan ${plan_id}`);
        p.status = "cancelled"; p.close_position = close_position; p.seq = ++botStore.seq;
        notifyPlanWaiters();
        saveBot();
        return textOut(`Cancel queued for ${plan_id}${close_position ? " (will also close an open position)" : ""}. The bot applies it on its next poll (~15s).`);
      } catch (err) {
        return textOut(`cancel_trade_plan Error: ${err.message}`);
      }
    }
  );

  const transport = new StreamableHTTPServerTransport({ sessionIdGenerator: undefined });
  await server.connect(transport);
  await transport.handleRequest(req, res, req.body);
});

const PORT = process.env.PORT || 3000;
app.listen(PORT, () => {
  console.log(`MCP Server running on port ${PORT}`);
  startTickerWs("futures").catch(() => {});
  startKlineWs("futures").catch(() => {});
  startKlinePrewarm();
  if (RELAY_URLS.length) {
    const ping = () => RELAY_URLS.forEach((u) => fetch(`${u}/ping`, { signal: AbortSignal.timeout(60000) }).catch(() => {}));
    ping();
    setInterval(ping, 8 * 60 * 1000).unref?.();     // keeps free relay services awake
  }
});
