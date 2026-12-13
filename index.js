import express from "express";
import crypto from "crypto";
import { McpServer } from "@modelcontextprotocol/sdk/server/mcp.js";
import { StreamableHTTPServerTransport } from "@modelcontextprotocol/sdk/server/streamableHttp.js";
import { z } from "zod";

const app = express();
app.use(express.json());

app.get("/", (req, res) => {
  res.send("Claude + Gemini + Binance MCP Server is Live!");
});

app.all("/mcp", async (req, res) => {
  const server = new McpServer({ name: "Gemini-Binance-MCP", version: "1.0.0" });

  // 1. Binance Top Movers + Raw Candle History (No Indicators)
  server.tool(
    "scan_binance_top_movers",
    "Fetch top high-volume moving USDT pairs from Binance along with recent candlestick history",
    {
      limit: z.number().optional().describe("Number of top coins to fetch (default 5)"),
      interval: z.enum(["15m", "1h", "4h"]).optional().describe("Candle timeframe (default 1h)"),
    },
    async ({ limit = 5, interval = "1h" }) => {
      try {
        const tickerUrl = ["https://data-api", ".binance.vision", "/api/v3/ticker/24hr"].join("");
        const res = await fetch(tickerUrl);
        const allTickers = await res.json();

        const topPairs = allTickers
          .filter((t) => t.symbol.endsWith("USDT") && !["USDCUSDT", "FDUSDUSDT", "TUSDUSDT", "USDPUSDT"].includes(t.symbol))
          .filter((t) => parseFloat(t.quoteVolume) > 50000000)
          .sort((a, b) => Math.abs(parseFloat(b.priceChangePercent)) - Math.abs(parseFloat(a.priceChangePercent)))
          .slice(0, limit);

        const results = [];
        for (const coin of topPairs) {
          const klineUrl = [
            "https://data-api",
            ".binance.vision",
            `/api/v3/klines?symbol=${coin.symbol}&interval=${interval}&limit=20`,
          ].join("");

          const kRes = await fetch(klineUrl);
          const klines = await kRes.json();

          const recentCandles = klines.map((k) => ({
            open: parseFloat(k[1]),
            high: parseFloat(k[2]),
            low: parseFloat(k[3]),
            close: parseFloat(k[4]),
            volume: Math.round(parseFloat(k[5])),
          }));

          results.push({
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
      } catch (err) {
        return { content: [{ type: "text", text: `Binance Market Error: ${err.message}` }] };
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

        const query = `timestamp=${Date.now()}`;
        const signature = crypto.createHmac("sha256", apiSecret).update(query).digest("hex");
        const accountUrl = ["https://api", ".binance.com", `/api/v3/account?${query}&signature=${signature}`].join("");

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
      
