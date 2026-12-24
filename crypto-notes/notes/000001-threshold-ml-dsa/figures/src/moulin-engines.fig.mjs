import { figure, SIZE } from "./kit.mjs";
import { bytes } from "./charts.mjs";

// Bytes that one party sends to prepare one attempt, in a batch of 32 at 17 signers. The prices are those of code/calc/moulin/engines.py and engine_modules.py.
const groups = [
  ["2", "OT from MLWE", [["OT triples (MASCOT)", 26.2e9, "published"], ["OT products, packed", 2.7e9], ["sign chains, failures capped", 46e6]]],
  ["3", "module-LWE, degree 256", [["fresh keys", 3.7e6]]],
  ["4a", "ring-LWE or ring-LPN", [["pairwise encryption (LowGear)", 2.6e9, "published"], ["joint proof (TopGear)", [58e6, 114e6], "published"], ["ring-LPN generator", [2.5e6, 17e6], "published"], ["our engine", 1.93e6, "main"]]],
];
export default figure({ alt: "Bytes to prepare one attempt at 17 signers with other preprocessing engines, by rung of the assumption. Engines from oblivious transfer cost 46 MB to 26.2 GB. Module-LWE of degree 256 costs 3.7 MB (119.9 MB for a batch of 32 at 17 of 25). Our ring-LWE engine costs 1.93 MB, against our estimates of 2.5 MB to 2.6 GB for published techniques on the same rung." }, (f) => {
  const x0 = 288, x1 = 600, lo = 6, hi = 11, px = (v) => x0 + (x1 - x0) * (Math.log10(v) - lo) / (hi - lo), rowH = 31, top = 24;
  let y = top; const rows = [];
  for (const [rung, title, items] of groups) {
    f.circle(34, y + 14, 14, { fill: "bg", stroke: "ink", sw: 2 }); f.text(34, y + 14, rung, { size: SIZE.small, weight: 700, anchor: "middle" });
    f.text(56, y + 14, title, { size: SIZE.small, weight: 600, halo: true }); y += 32;
    for (const it of items) { rows.push([y + rowH / 2, ...it]); y += rowH; }
    y += 12; }
  const bottom = y - 8;
  for (let e = lo; e <= hi; e++) { f.line([px(10 ** e), top + 28], [px(10 ** e), bottom], { stroke: "rule", sw: 1, layer: "back" });
    f.text(px(10 ** e), bottom + 8, bytes(10 ** e), { size: SIZE.min, color: "ink2", anchor: "middle", v: "top" }); }
  for (const [cy, name, v, kind] of rows) { const fam = kind === "published" ? "published" : "moulin", ends = Array.isArray(v) ? v : [v], ours = fam === "moulin";
    f.text(56, cy, name, { size: SIZE.small, color: ours ? undefined : "ink2", tone: ours ? "moulin" : undefined, weight: kind === "main" ? 700 : 400 });
    if (ends.length > 1) f.line([px(ends[0]), cy], [px(ends[1]), cy], { stroke: "ink2", sw: 2 });
    for (const e of ends) f.marker(px(e), cy, fam, { r: 6.5, hollow: kind !== "main", edge: "bg" });
    const label = ends.length > 1 ? ends[0] / 1e6 + " to " + bytes(ends[1]) : bytes(ends[0]), last = px(ends[ends.length - 1]), left = last > 520;
    f.text(left ? px(ends[0]) - 12 : last + 12, cy, label, { size: SIZE.min, weight: 600, anchor: left ? "end" : "start", halo: true, color: "ink" }); }
  f.text((x0 + x1) / 2, bottom + 34, "bytes a party sends to prepare an attempt", { size: SIZE.small, weight: 500, anchor: "middle", v: "top" });
});
