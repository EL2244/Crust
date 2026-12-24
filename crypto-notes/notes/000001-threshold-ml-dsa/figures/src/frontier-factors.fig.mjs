import fs from "node:fs";
import { figure, SIZE } from "./kit.mjs";
import { bytes } from "./designs.mjs";

const D = Object.fromEntries(JSON.parse(fs.readFileSync(new URL("./data/factors.json", import.meta.url))).rows.map((r) => [r.id, r]));
const GROUPS = [
  ["ring-LWE engine, 16 corrupt", [["moulin-unaided", "one scalar", "moulin"]]],
  ["Shamir engine, 8 corrupt", [["gyre", "wrapped", "gyre"], ["moulin-majority", "one scalar", "moulin"]]],
  ["packed Shamir engine, 8 corrupt", [["moulin-packed", "one scalar", "moulin"]]]];
const two = (v) => String(+v.toPrecision(2));

export default figure({ alt: "Bytes for one signature at 17 of 25 as a product of three factors on a logarithmic axis: secret products per attempt, attempts, and bytes per product, for unaided Moulin, majority Gyre, majority Moulin and packed Moulin." }, (f) => {
  const l = 124, r = 560, lo = Math.log10(3e4), hi = Math.log10(5e6), px = (v) => l + (r - l) * (Math.log10(v) - lo) / (hi - lo), h = 26;
  let y = 62;
  f.text((l + r) / 2, 16, "products, then bytes, for one signature (log scale)", { size: SIZE.small, weight: 500, anchor: "middle" });
  for (const [name, rows] of GROUPS) {
    f.line([20, y], [624, y], { stroke: "rule", sw: 1, layer: "back" }); y += 17; f.text(20, y, name, { size: SIZE.min, color: "ink2", halo: true }); y += 29;
    for (const [id, label, fam] of rows) {
      const t = f.tone(fam);
      f.marker(27, y, fam, { r: 5.5 }); f.text(40, y, label, { size: SIZE.small, weight: 600, tone: fam });
      const d = D[id], a = 1 / d.accept, x1 = px(d.products), x2 = px(d.products * a), x3 = px(d.total), per = d.total / (d.products * a);
      f.rect(l, y - h / 2, x1 - l, h, { fill: t.line, r: 0, sw: 0 });
      f.rect(x1, y - h / 2, x2 - x1, h, { fill: t.fill, stroke: t.line, sw: 1.3, r: 0 });
      f.rect(x2, y - h / 2, x3 - x2, h, { fill: "bg", stroke: t.line, sw: 1.3, r: 0 });
      f.text((l + x1) / 2, y, Math.round(d.products / 1000) + "k", { size: SIZE.min, weight: 600, color: t.on, anchor: "middle" });
      f.text((x1 + x2) / 2, y, "×" + +a.toPrecision(a < 2 ? 3 : 2), { size: SIZE.min, color: t.text, anchor: "middle" });
      const narrow = x3 - x2 < 50, lab = f.text(narrow ? x3 + 6 : (x2 + x3) / 2, y, "×" + two(per) + " B", { size: SIZE.min, anchor: narrow ? "start" : "middle", halo: narrow });
      f.text((narrow ? lab.r : x3) + 8, y, bytes(d.total), { size: SIZE.small, weight: 600, halo: true });
      y += 36; }
    y -= 10; }
  [1e5, 1e6].forEach((v, i) => { f.line([px(v), 50], [px(v), y], { stroke: "rule", sw: 1, layer: "back" }); f.text(px(v), 42, ["$10^5$", "$10^6$"][i], { size: SIZE.min, color: "ink2", anchor: "middle" }); });
  f.line([20, y], [624, y], { stroke: "rule", sw: 1, layer: "back" }); y += 22;
  const s = f.tone("stock"), key = (x, fill, text) => { f.rect(x, y - 7, 22, 14, { fill, stroke: s.line, sw: 1.3, r: 0 }); f.text(x + 30, y, text, { size: SIZE.small, color: "ink2" }); };
  key(20, s.line, "products per attempt"); key(232, s.fill, "attempts"); key(350, "bg", "bytes per product");
  f.brace([20, y + 14], [324, y + 14], "set by the circuit"); f.brace([350, y + 14], [508, y + 14], "mostly the engine");
});
