import express from "express";
import crypto from "crypto";
import { McpServer } from "@modelcontextprotocol/sdk/server/mcp.js";
import { StreamableHTTPServerTransport } from "@modelcontextprotocol/sdk/server/streamableHttp.js";
import { z } from "zod";

const app = express();
app.use(express.json());

app.get("/", (req, res) => {
  res.send("Claude + Gemini + Crypto Market MCP Server v2 is Live!");
});

app.all("/mcp", async (req, res) => {
  const server = new McpServer({ name: "Gemini-Binance-MCP", version: "2.0.0" });

  // 1. Top Movers + Candles Scanner (Binance Vision + Bybit Auto-Fallback)
  server.tool(
    "scan_binance_top_movers",
    "Fetch top high-volume moving USDT pairs along with recent candlestick history",
    {
      limit: z.number().optional().describe("Number of top coins to fetch (default 5)"),
      interval: z.enum(["15m", "1h", "4h"]).optional().describe("Candle timeframe (default 1h)"),
    },
    async ({ limit = 5, interval = "1h" }) => {
      try {
        const tickerHost = ["https://data-api", ".binance", ".vision"].join("");
        const res = await fetch(`${tickerHost}/api/v3/ticker/24hr`, {
          headers: { "User-Agent": "Mozilla/5.0" },
        });
        const allTickers = await res.json();

        // Agar Binance array bheje toh Binance data use karo
        if (Array.isArray(allTickers)) {
          const excluded = ["USDCUSDT", "FDUSDUSDT", "TUSDUSDT", "USDPUSDT", "EURUSDT"];
          const topPairs = allTickers
            .filter((t) => t.symbol.endsWith("USDT") && !excluded.includes(t.symbol))
            .filter((t) => parseFloat(t.quoteVolume) > 50000000)
            .sort((a, b) => Math.abs(parseFloat(b.priceChangePercent)) - Math.abs(parseFloat(a.priceChangePercent)))
            .slice(0, limit);

          const results = [];
          for (const coin of topPairs) {
            const kRes = await fetch(`${tickerHost}/api/v3/klines?symbol=${coin.symbol}&interval=${interval}&limit=20`);
            const klines = await kRes.json();

            const recentCandles = Array.isArray(klines)
              ? klines.map((k) => ({
                  open: parseFloat(k[1]),
                  high: parseFloat(k[2]),
                  low: parseFloat(k[3]),
                  close: parseFloat(k[4]),
                  volume: Math.round(parseFloat(k[5])),
                }))
              : [];

            results.push({
              source: "Binance",
              symbol: coin.symbol,
              timeframe: interval,
              currentPrice: parseFloat(coin.lastPrice),
              change24hPercent: parseFloat(coin.priceChangePercent),
              high24h: parseFloat(coin.highPrice),
              low24h: parseFloat(coin.lowPrice),
              volume24hUSDT: Math.round(parseFloat(coin.quoteVolume)),
              recent20Candles: recentCandles,
            });
          }
          return { content: [{ type: "text", text: JSON.stringify(results, null, 2) }] };
        }

        // Fallback: Agar Binance US region block kare toh Bybit Public Spot API use karo
        const bybitHost = ["https://api", ".bybit", ".com"].join("");
        const bRes = await fetch(`${bybitHost}/v5/market/tickers?category=spot`);
        const bData = await bRes.json();
        const bList = bData?.result?.list || [];

        if (!Array.isArray(bList) || bList.length === 0) {
          return {
            content: [{ type: "text", text: `Binance Error: ${JSON.stringify(allTickers)} | Bybit Error: ${JSON.stringify(bData)}` }],
          };
        }

        const bybitIntervalMap = { "15m": "15", "1h": "60", "4h": "240" };
        const topBybit = bList
          .filter((t) => t.symbol.endsWith("USDT") && !["USDCUSDT", "FDUSDUSDT", "USDEUSDT"].includes(t.symbol))
          .filter((t) => parseFloat(t.turnover24h) > 30000000)
          .sort((a, b) => Math.abs(parseFloat(b.price24hPcnt)) - Math.abs(parseFloat(a.price24hPcnt)))
          .slice(0, limit);

        const fallbackResults = [];
        for (const coin of topBybit) {
          const kRes = await fetch(`${bybitHost}/v5/market/kline?category=spot&symbol=${coin.symbol}&interval=${bybitIntervalMap[interval]}&limit=20`);
          const kJson = await kRes.json();
          const klines = (kJson?.result?.list || []).reverse();

          const recentCandles = klines.map((k) => ({
            open: parseFloat(k[1]),
            high: parseFloat(k[2]),
            low: parseFloat(k[3]),
            close: parseFloat(k[4]),
            volume: Math.round(parseFloat(k[5])),
          }));

          fallbackResults.push({
            source: "Bybit (Binance US Block Fallback)",
            symbol: coin.symbol,
            timeframe: interval,
            currentPrice: parseFloat(coin.lastPrice),
            change24hPercent: Number((parseFloat(coin.price24hPcnt) * 100).toFixed(2)),
            high24h: parseFloat(coin.highPrice24h),
            low24h: parseFloat(coin.lowPrice24h),
            volume24hUSDT: Math.round(parseFloat(coin.turnover24h)),
            recent20Candles: recentCandles,
          });
        }

        return { content: [{ type: "text", text: JSON.stringify(fallbackResults, null, 2) }] };
      } catch (err) {
        return { content: [{ type: "text", text: `Market Scanner Error: ${err.message}` }] };
      }
    }
  );

  // 2. Read-Only Binance Account Balance Check
  server.tool(
    "get_binance_balance",
    "Check available balances in Binance Spot wallet using Read-Only API key",
    {},
    async () => {
      try {
        const apiKey = process.env.BINANCE_API_KEY?.trim();
        const apiSecret = process.env.BINANCE_API_SECRET?.trim();
        if (!apiKey || !apiSecret) {
          return { content: [{ type: "text", text: "Error: BINANCE_API_KEY ya BINANCE_API_SECRET Render mein set nahi hai." }] };
        }

        const apiHost = ["https://api", ".binance", ".com"].join("");
        const query = `timestamp=${Date.now()}`;
        const signature = crypto.createHmac("sha256", apiSecret).update(query).digest("hex");
        const accountUrl = `${apiHost}/api/v3/account?${query}&signature=${signature}`;

        const res = await fetch(accountUrl, { headers: { "X-MBX-APIKEY": apiKey } });
        const data = await res.json();
        if (!res.ok) {
          return { content: [{ type: "text", text: `Binance Account Error (${res.status}): ${JSON.stringify(data)}` }] };
        }

        const balances = (data.balances || []).filter((b) => parseFloat(b.free) > 0 || parseFloat(b.locked) > 0);
        return { content: [{ type: "text", text: JSON.stringify(balances, null, 2) }] };
      } catch (err) {
        return { content: [{ type: "text", text: `Balance Error: ${err.message}` }] };
      }
    }
  );

  // 3. Google Gemini Reasoning Tool
  server.tool(
    "ask_gemini",
    "Ask Google Gemini for market structure analysis, SL/TP levels, and debate with Claude",
    { prompt: z.string().describe("Market data and Claude's arguments for Gemini to analyze") },
    async ({ prompt }) => {
      try {
        const apiKey = process.env.GEMINI_API_KEY?.trim();
        if (!apiKey) {
          return { content: [{ type: "text", text: "Error: GEMINI_API_KEY Render mein set nahi hai." }] };
        }

        const geminiUrl = [
          "https://generativelanguage",
          ".googleapis.com",
          "/v1beta/models/",
          "gemini-2.5-flash:generateContent",
        ].join("");

        const response = await fetch(geminiUrl, {
          method: "POST",
          headers: {
            "Content-Type": "application/json",
            "x-goog-api-key": apiKey,
          },
          body: JSON.stringify({
            contents: [{ parts: [{ text: prompt }] }],
          }),
        });

        const data = await response.json();
        if (!response.ok) {
          return {
            content: [{ type: "text", text: `Gemini API Error (${response.status}): ${data?.error?.message || JSON.stringify(data)}` }],
          };
        }

        const reply = data?.candidates?.[0]?.content?.parts?.[0]?.text || "Gemini se koi jawab nahi mila.";
        return { content: [{ type: "text", text: reply }] };
      } catch (err) {
        return { content: [{ type: "text", text: `Gemini Server Error: ${err.message}` }] };
      }
    }
  );

  const transport = new StreamableHTTPServerTransport({ sessionIdGenerator: undefined });
  await server.connect(transport);
  await transport.handleRequest(req, res, req.body);
});

const PORT = process.env.PORT || 3000;
app.listen(PORT, () => console.log(`MCP Server running on port ${PORT}`));
            
