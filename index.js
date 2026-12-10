import express from "express";
import { McpServer } from "@modelcontextprotocol/sdk/server/mcp.js";
import { StreamableHTTPServerTransport } from "@modelcontextprotocol/sdk/server/streamableHttp.js";
import { z } from "zod";

const app = express();
app.use(express.json());

app.get("/", (req, res) => {
  res.send("Gemini MCP Server is Live!");
});

app.all("/mcp", async (req, res) => {
  const server = new McpServer({ name: "Gemini-Helper", version: "1.0.0" });

  server.tool(
    "ask_gemini",
    "Ask Google Gemini for a second opinion, analysis, or problem solving",
    { prompt: z.string().describe("The question or problem for Gemini") },
    async ({ prompt }) => {
      try {
        const apiKey = process.env.GEMINI_API_KEY?.trim();
        if (!apiKey) {
          return { content: [{ type: "text", text: "Error: GEMINI_API_KEY Render mein set nahi hai." }] };
        }

        const baseUrl = "https://generativelanguage.googleapis.com";
        const path = "/v1beta/models/gemini-2.5-flash:generateContent";
        const fullUrl = `${baseUrl}${path}?key=${encodeURIComponent(apiKey)}`;

        const response = await fetch(fullUrl, {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ contents: [{ parts: [{ text: prompt }] }] }),
        });

        const data = await response.json();
        if (!response.ok) {
          console.error("Gemini API Error:", JSON.stringify(data));
          return {
            content: [{ type: "text", text: `Gemini API Error (${response.status}): ${data?.error?.message || JSON.stringify(data)}` }],
          };
        }

        const reply = data?.candidates?.[0]?.content?.parts?.[0]?.text || "Koi jawab nahi mila.";
        return { content: [{ type: "text", text: reply }] };
      } catch (err) {
        console.error("Fetch Exception:", err);
        return { content: [{ type: "text", text: `Server Error: ${err.message} (${err.cause?.message || "no cause"})` }] };
      }
    }
  );

  const transport = new StreamableHTTPServerTransport({ sessionIdGenerator: undefined });
  await server.connect(transport);
  await transport.handleRequest(req, res, req.body);
});

const PORT = process.env.PORT || 3000;
app.listen(PORT, () => console.log(`MCP Server running on port ${PORT}`));
          
