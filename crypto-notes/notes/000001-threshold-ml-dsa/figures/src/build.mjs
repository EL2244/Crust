// Usage: node build.mjs [--look DIR] [file.fig.mjs ...]
// Writes NAME.svg and NAME-dark.svg beside src/, and reports labels that overlap, leave the page or are too small.
// With --look it also writes DIR/NAME.png: light and dark at full size, and light at a phone's width.
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFile } from "node:child_process";
import { fileURLToPath, pathToFileURL } from "node:url";
import { Resvg } from "@resvg/resvg-js";
import { Canvas, SIZE } from "./kit.mjs";
import { plain } from "./plain.mjs";

const here = path.dirname(fileURLToPath(import.meta.url)), out = path.dirname(here), args = process.argv.slice(2);
const li = args.indexOf("--look"), look = li >= 0 ? args.splice(li, 2)[1] : null;
const files = args.length ? args : fs.readdirSync(here).filter((x) => x.endsWith(".fig.mjs")).sort();
const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

function render(fig, theme) {
  const f = new Canvas(fig.meta, theme);
  fig.draw(f);
  const h = Math.ceil(fig.meta.h ?? Math.max(...f.extent.map((b) => b.b)) + f.pad), c = f.c, faults = [];
  f.labels.forEach((a, i) => {
    if (/\b(null|undefined|NaN)\b/.test(a.s)) faults.push("no value: " + a.s);
    if (/[\\$]|\*\*/.test(plain(a.s))) faults.push("markup left in the description: " + plain(a.s));
    if (a.size < SIZE.min && !a.free) faults.push("too small (" + a.size + "): " + a.s);
    if (a.b.l < 4 || a.b.t < 4 || a.b.r > f.w - 4 || a.b.b > h - 4) faults.push("leaves the page: " + a.s);
    for (const b of f.labels.slice(i + 1))
      if (Math.min(a.b.r, b.b.r) - Math.max(a.b.l, b.b.l) > 1 && Math.min(a.b.b, b.b.b) - Math.max(a.b.t, b.b.t) > 2) faults.push("overlap: " + a.s + "  ||  " + b.s);
  });
  for (const b of f.extent) if (b.l < -0.5 || b.r > f.w + 0.5 || b.t < -0.5 || b.b > h + 0.5) { faults.push("a shape leaves the page near " + Math.round(b.x) + "," + Math.round(b.y)); break; }
  const hatch = f.hatched ? '<pattern id="hatch" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><path d="M0 0V6" stroke="' + c.ink2 + '" stroke-width="2.4"/></pattern>' : "";
  const body = f.layers.back.join("") + f.layers.mid.join("") + f.layers.top.join("");
  const svg = '<svg xmlns="http://www.w3.org/2000/svg" width="' + f.w + '" height="' + h + '" viewBox="0 0 ' + f.w + " " + h + '" role="img">\n<title>' + esc(fig.meta.alt) +
    "</title>\n<desc>" + esc(f.labels.map((l) => plain(l.s)).join(" | ")) + "</desc>\n<defs>" + hatch + f.G.defs() + '</defs>\n<rect width="' + f.w + '" height="' + h + '" rx="12" fill="' + c.bg + '"/>' + body + "\n</svg>\n";
  return { svg, w: f.w, h, faults };
}
const png = (svg, width) => new Resvg(svg, { fitTo: { mode: "width", value: Math.round(width) }, font: { loadSystemFonts: false } }).render().asPng();

// Figures adapt the data that they load, so each one is drawn in a process of its own.
let bad = 0;
if (files.length > 1) {
  const todo = files.splice(0), one = (file) => new Promise((done) => execFile(process.execPath, [fileURLToPath(import.meta.url), ...(look ? ["--look", look] : []), file], (err, stdout, stderr) => { process.stdout.write(stdout); process.stderr.write(stderr); if (err) bad++; done(); }));
  await Promise.all(Array.from({ length: Math.min(4, os.availableParallelism()) }, async () => { while (todo.length) await one(todo.shift()); }));
}
for (const file of files) {
  const fig = (await import(pathToFileURL(path.resolve(here, file)))).default, name = path.basename(file, ".fig.mjs");
  if (!fig.meta.alt) throw new Error(file + ": the figure needs an alt text");
  const L = render(fig, "light"), D = render(fig, "dark");
  fs.writeFileSync(path.join(out, name + ".svg"), L.svg); fs.writeFileSync(path.join(out, name + "-dark.svg"), D.svg);
  console.log(name + ": " + L.w + " by " + L.h + ", " + Math.round(L.svg.length / 1000) + " kB" + L.faults.map((x) => "\n  " + x).join(""));
  bad += L.faults.length;
  if (look) {
    fs.mkdirSync(look, { recursive: true });
    const img = (svg, x, w) => '<image x="' + x + '" y="16" width="' + w + '" height="' + (L.h * w / L.w) + '" href="data:image/png;base64,' + png(svg, w * 1.5).toString("base64") + '"/>';
    const phone = 358, W = 2 * L.w + phone + 96;
    fs.writeFileSync(path.join(look, name + ".png"), png('<svg xmlns="http://www.w3.org/2000/svg" width="' + W + '" height="' + (L.h + 32) + '"><rect width="' + (L.w + 32) + '" height="100%" fill="#fff"/><rect x="' + (L.w + 32) + '" width="' + (L.w + 32) +
      '" height="100%" fill="#0d1117"/><rect x="' + (2 * L.w + 64) + '" width="' + (phone + 32) + '" height="100%" fill="#fff"/>' + img(L.svg, 16, L.w) + img(D.svg, L.w + 48, L.w) + img(L.svg, 2 * L.w + 80, phone) + "</svg>", W * 1.1));
    fs.writeFileSync(path.join(look, name + "-light.png"), png(L.svg, L.w * 1.6)); fs.writeFileSync(path.join(look, name + "-dark.png"), png(D.svg, L.w * 1.6));
  }
}
process.exitCode = bad ? 1 : 0;
