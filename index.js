import express from "express";
import { McpServer } from "@modelcontextprotocol/sdk/server/mcp.js";
import { StreamableHTTPServerTransport } from "@modelcontextprotocol/sdk/server/streamableHttp.js";
import { z } from "zod";

const app = express();
app.use(express.json());

app.get("/", (req, res) => {
  res.send("3-AI Trading Council MCP Server is Live!");
});

app.all("/mcp", async (req, res) => {
  const server = new McpServer({ name: "Trading-Council-MCP", version: "1.0.0" });

  // 1. Google Gemini Reasoning Tool (gemini-2.5-pro)
  server.tool(
    "ask_gemini",
    "Ask Google Gemini (Pro Reasoning) for deep market analysis, risk evaluation, or debate",
    { prompt: z.string().describe("Trading setup, data, or other AIs' arguments for Gemini to critique") },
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
          "gemini-2.5-pro:generateContent",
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

  // 2. Mistral Reasoning Tool (magistral-medium-latest)
  server.tool(
    "ask_mistral",
    "Ask Mistral Reasoning AI for quantitative logic, edge-case checking, or debate",
    { prompt: z.string().describe("Trading setup, data, or other AIs' arguments for Mistral to critique") },
    async ({ prompt }) => {
      try {
        const apiKey = process.env.MISTRAL_API_KEY?.trim();
        if (!apiKey) {
          return { content: [{ type: "text", text: "Error: MISTRAL_API_KEY Render mein set nahi hai." }] };
        }

        const mistralUrl = [
          "https://api",
          ".mistral.ai",
          "/v1/chat/completions",
        ].join("");

        const response = await fetch(mistralUrl, {
          method: "POST",
          headers: {
            "Content-Type": "application/json",
            "Authorization": `Bearer ${apiKey}`,
          },
          body: JSON.stringify({
            model: "magistral-medium-latest",
            messages: [{ role: "user", content: prompt }],
          }),
        });

        const data = await response.json();
        if (!response.ok) {
          return {
            content: [{ type: "text", text: `Mistral API Error (${response.status}): ${data?.error?.message || JSON.stringify(data)}` }],
          };
        }

        const reply = data?.choices?.[0]?.message?.content || "Mistral se koi jawab nahi mila.";
        return { content: [{ type: "text", text: reply }] };
      } catch (err) {
        return { content: [{ type: "text", text: `Mistral Server Error: ${err.message}` }] };
      }
    }
  );

  const transport = new StreamableHTTPServerTransport({ sessionIdGenerator: undefined });
  await server.connect(transport);
  await transport.handleRequest(req, res, req.body);
});

const PORT = process.env.PORT || 3000;
app.listen(PORT, () => console.log(`MCP Server running on port ${PORT}`));
