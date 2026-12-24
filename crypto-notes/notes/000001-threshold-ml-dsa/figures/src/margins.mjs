// What the two figures of margins share: the rows of data/margins.json, and how they are drawn.
import fs from "node:fs";
import { SIZE } from "./kit.mjs";
const { rows, further } = JSON.parse(fs.readFileSync(new URL("./data/margins.json", import.meta.url)));
/** The rows with these labels, in this order. A pair gives the label and the name to print. */
export const pick = (labels) => labels.map((x) => { const [id, name = id] = [x].flat(); return [name, ...[...rows, ...further].find((r) => r[0] === id).slice(1)]; });
export function draw(f, rows) {
  const x0 = 214, x1 = 520, xe = 622, min = -76, max = 18, top = 52, step = 32, px = (v) => x0 + (x1 - x0) * (v - min) / (max - min), bottom = top + step * rows.length;
  const num = (v) => (v > 0.05 ? "+" : v < -0.05 ? "\u2212" : "") + Math.abs(v).toFixed(1);
  for (const t of [-60, -40, -20]) { f.line([px(t), top - 4], [px(t), bottom], { stroke: "rule", sw: 1, layer: "back" }); f.text(px(t), bottom + 8, "\u2212" + Math.abs(t), { size: SIZE.min, color: "ink2", anchor: "middle", v: "top" }); }
  f.line([px(0), top - 10], [px(0), bottom], { stroke: "ink", sw: 2, layer: "back" }); f.text(px(0), bottom + 8, "0", { size: SIZE.min, color: "ink2", anchor: "middle", v: "top" });
  f.text(px(0), top - 16, "standard key", { size: SIZE.small, weight: 600, anchor: "middle", v: "bottom" });
  f.text(xe, top - 16, "online error", { size: SIZE.small, weight: 600, anchor: "end", v: "bottom" });
  rows.forEach(([label, family, margin, near, tag, online], i) => { const y = top + step * (i + 0.5), tone = f.tone(family), large = online !== null && online > -100;
    f.text(20, y, label, { size: SIZE.small, weight: 600, tone: family });
    if (near !== null) { f.line([px(near), y], [px(margin), y], { stroke: tone.line, sw: 1.5, dash: "4 4", layer: "back" });
      f.marker(px(near), y, family, { r: 6.5, hollow: true }); f.text(px(near) - 12, y, num(near), { size: SIZE.min, anchor: "end", halo: true }); }
    f.marker(px(margin), y, family, { r: 6.5, hollow: true });
    if (tag && margin > -5) { f.text(px(Math.min(0, margin)) - 12, y, tag, { size: SIZE.min, anchor: "end", color: "ink2", halo: true }); f.text(px(Math.max(0, margin)) + 12, y, num(margin), { size: SIZE.min }); }
    else if (tag) f.text(px(margin) - 12, y, tag + ", " + num(margin), { size: SIZE.min, anchor: "end", halo: true });
    else f.text(px(Math.max(margin, 0)) + 12, y, num(margin), { size: SIZE.min });
    f.text(xe, y, online === null ? "none" : "$2^{" + online + "}$", { size: online === null ? SIZE.small : SIZE.head, anchor: "end", color: large ? "ink" : "ink2", halo: large ? "panel" : false }); });
  f.text((x0 + x1) / 2, bottom + 30, "bits against one ML-DSA-65 key", { size: SIZE.small, weight: 500, anchor: "middle", v: "top" });
  f.line([24, bottom + 74], [64, bottom + 74], { stroke: "ink2", sw: 1.5, dash: "4 4" }); f.note(76, bottom + 74, "one protocol: its proof ends on rung 2 (left) or on rung 3 (right)");
  f.rect(24, bottom + 89, 40, 20, { fill: "panel", r: 4 }); f.note(76, bottom + 99, "an online error above $2^{-100}$");
}
