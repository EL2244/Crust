// Text and math as outlines, so that a figure looks the same everywhere and its layout can be measured.
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import * as fontkit from "fontkit";

const require = createRequire(import.meta.url);
const { mathjax } = require("mathjax-full/js/mathjax.js");
const { TeX } = require("mathjax-full/js/input/tex.js");
const { SVG } = require("mathjax-full/js/output/svg.js");
const { liteAdaptor } = require("mathjax-full/js/adaptors/liteAdaptor.js");
const { RegisterHTMLHandler } = require("mathjax-full/js/handlers/html.js");
require("mathjax-full/js/input/tex/base/BaseConfiguration.js");
require("mathjax-full/js/input/tex/ams/AmsConfiguration.js");
require("mathjax-full/js/input/tex/boldsymbol/BoldsymbolConfiguration.js");

const adaptor = liteAdaptor();
RegisterHTMLHandler(adaptor);
const tex = mathjax.document("", {
  InputJax: new TeX({ packages: ["base", "ams", "boldsymbol"], formatError: (_, e) => { throw e; } }),
  OutputJax: new SVG({ fontCache: "none" }),
});

const FONT_DIRS = [process.env.INTER_DIR, "/usr/share/fonts/opentype/inter", "/usr/share/fonts/truetype/inter",
  "/Library/Fonts", path.join(process.env.HOME || "", "Library/Fonts")].filter(Boolean);
const FILES = { 400: "Inter-Regular", 500: "Inter-Medium", 600: "Inter-SemiBold", 700: "Inter-Bold", i400: "Inter-Italic" };
const fonts = {};
function font(key) {
  if (fonts[key]) return fonts[key];
  for (const d of FONT_DIRS) for (const ext of [".otf", ".ttf"]) {
    const p = path.join(d, FILES[key] + ext);
    if (fs.existsSync(p)) return (fonts[key] = fontkit.openSync(p));
  }
  throw new Error("The font " + FILES[key] + " was not found. Install Inter (Debian: fonts-inter) or set INTER_DIR.");
}

// TeX's x-height is smaller than Inter's, so math is set a little larger than the text beside it.
const MATH_SCALE = 1.14;
const n1 = (x) => +x.toFixed(1), n4 = (x) => +x.toFixed(5);

export class Glyphs {
  constructor() { this.ids = new Map(); }
  id(d) { if (!this.ids.has(d)) this.ids.set(d, "g" + this.ids.size.toString(36)); return this.ids.get(d); }
  defs() { return [...this.ids].map(([d, id]) => '<path id="' + id + '" d="' + d + '"/>').join(""); }
}

const mathCache = new Map();
function setMath(src, display) {
  const key = (display ? "D" : "T") + src;
  if (!mathCache.has(key)) {
    const svg = adaptor.firstChild(tex.convert(src, { display }));
    const [x0, y0, w, h] = adaptor.getAttribute(svg, "viewBox").split(" ").map(Number);
    mathCache.set(key, { inner: adaptor.innerHTML(svg), x0, w, up: -y0, down: h + y0 });
  }
  return mathCache.get(key);
}

// A run is a piece of one line: plain text in one weight, or one formula.
function textRun(s, size, weight, italic) {
  const f = font(italic ? "i400" : weight), run = f.layout(s, { calt: false }), k = size / f.unitsPerEm;
  const missing = run.glyphs.findIndex((g) => g.id === 0);
  if (missing >= 0) throw new Error("Inter lacks a character of \"" + s + "\"; set it as math.");
  return { w: run.advanceWidth * k, up: size * 0.74, down: size * 0.22, draw(x, y, fill, G) {
    let cx = 0, out = "";
    run.glyphs.forEach((g, i) => {
      const d = g.path.toSVG();
      if (d) out += '<use href="#' + G.id(d) + '"' + (cx ? ' x="' + Math.round(cx) + '"' : "") + "/>";
      cx += run.positions[i].xAdvance;
    });
    return out ? '<g fill="' + fill + '" transform="translate(' + n1(x) + " " + n1(y) + ") scale(" + n4(k) + " " + n4(-k) + ')">' + out + "</g>" : "";
  } };
}
function mathRun(s, size, display) {
  const m = setMath(s, display), k = size * MATH_SCALE / 1000;
  return { w: m.w * k, up: m.up * k, down: m.down * k, draw(x, y, fill, G) {
    const inner = m.inner
      .replace(/<path data-c="[^"]*" d="([^"]*)"( transform="[^"]*")?><\/path>/g, (_, d, t) => (d ? '<use href="#' + G.id(d) + '"' + (t || "") + "/>" : ""))
      .replace(/ data-[a-z-]+="[^"]*"/g, "").replace(/currentColor/g, fill);
    return '<g transform="translate(' + n1(x - m.x0 * k) + " " + n1(y) + ") scale(" + n4(k) + ')">' + inner + "</g>";
  } };
}

// Splits "words $math$ **bold** *italic*" into tokens at which a line may break.
function tokens(s, size, weight) {
  const out = [];
  for (const part of s.split(/(\$\$[^$]+\$\$|\$[^$]+\$|\*\*[^*]+\*\*|\*[^*]+\*)/).filter(Boolean)) {
    if (part.startsWith("$$")) out.push({ run: mathRun(part.slice(2, -2), size, true) });
    else if (part.startsWith("$")) out.push({ run: mathRun(part.slice(1, -1), size, false) });
    else {
      const bold = part.startsWith("**"), italic = !bold && part.startsWith("*");
      const body = bold ? part.slice(2, -2) : italic ? part.slice(1, -1) : part;
      for (const w of body.split(/( +)/).filter(Boolean))
        out.push(w.trim() ? { run: textRun(w, size, bold ? 600 : weight, italic) } : { space: textRun(" ", size, weight).w });
    }
  }
  return out;
}

// Lays out a label. A newline breaks a line, and a width wraps at spaces.
export function layout(s, { size = 16, weight = 400, width = Infinity, leading = 1.3 } = {}) {
  const lines = [];
  for (const para of String(s).split("\n")) {
    let cur = [], w = 0, pend = 0;
    const ts = tokens(para, size, weight);
    for (let i = 0; i < ts.length; ) {
      if (ts[i].space) { pend = ts[i].space; i++; continue; }
      const word = [];
      while (i < ts.length && !ts[i].space) word.push(ts[i++].run);
      const ww = word.reduce((a, r) => a + r.w, 0);
      if (cur.length && w + pend + ww > width + 0.5) { lines.push({ runs: cur, w }); cur = []; w = 0; pend = 0; }
      if (!cur.length) pend = 0;
      let x = w + pend;
      for (const r of word) { cur.push({ r, x }); x += r.w; }
      w = x; pend = 0;
    }
    lines.push({ runs: cur, w });
  }
  let y = 0;
  lines.forEach((l, i) => {
    l.up = Math.max(size * 0.74, ...l.runs.map((t) => t.r.up));
    l.down = Math.max(size * 0.22, ...l.runs.map((t) => t.r.down));
    y += i === 0 ? l.up : Math.max(size * leading, lines[i - 1].down + l.up + size * 0.18);
    l.base = y;
  });
  const w = Math.max(0, ...lines.map((l) => l.w)), h = y + lines[lines.length - 1].down;
  // The optical middle lies halfway between the first line's cap height and the last baseline.
  const mid = (lines[0].base - size * 0.72 + lines[lines.length - 1].base) / 2;
  return { w, h, mid, lines, size, draw(x, top, fill, align, G) {
    return lines.map((l) => {
      const dx = align === "middle" ? (w - l.w) / 2 : align === "end" ? w - l.w : 0;
      return l.runs.map((t) => t.r.draw(x + dx + t.x, top + l.base, fill, G)).join("");
    }).join("");
  } };
}
