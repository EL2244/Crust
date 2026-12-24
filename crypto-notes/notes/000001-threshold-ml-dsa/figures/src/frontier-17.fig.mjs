import { figure, SIZE } from "./kit.mjs";
import { bytes } from "./charts.mjs";
import { D, bytes as rounded } from "./designs.mjs";

// Tables 3 and 4 of ideas/across/frontier-tables.md.
const GROUPS = [
  ["yardsticks", [["frost", "FROST", "classical"], ["plain-list", "plain list", "list"]]],
  ["keys that end", [["nilas", "Nilas", "short"]]],
  ["one long-term key, an honest majority", [["frazil", "Frazil", "moulin"], ["frazil-robust", "Robust Frazil", "moulin"], ["pingo", "Pingo", "joint"], ["serac", "Serac", "moulin"], ["yedoma", "Yedoma, all online", "moulin"], ["nunatak-cores", "Nunatak on cores", "gyre"],
    ["frazil-large", "Frazil, large groups", "moulin"], ["moulin-packed", "Packed Moulin", "moulin"], ["moulin-majority", "Majority Moulin", "moulin"], ["gyre", "Gyre", "gyre"], ["gyre-band", "with band opening", "gyre"]]],
  ["one long-term key, 13 of 25 approve and the other holders help", [["pingo-helpers", "Pingo for helpers", "joint"], ["moulin-helped", "Helped Moulin", "moulin"], ["gyre-helped", "Helped Gyre", "gyre"]]],
  ["one long-term key, nobody helps", [["graupel", "Graupel", "graupel"], ["moulin-blocks", "Moulin in blocks", "moulin"], ["moulin-unaided", "Unaided Moulin", "moulin"]]],
  ["weaker goals", [["glaze-samples-87", "Glaze, samples, 87$^{\\ast}$", "joint"], ["rime-ramp", "Rime on a ramp$^{\\dagger}$", "rime"], ["rime-earned-87", "Rime, earned, 87$^{\\ddagger}$", "rime"], ["glaze-samples", "Glaze on samples$^{\\ast}$", "joint"]]]];
const time = (v) => (v >= 100 ? +(v / 1000).toPrecision(v >= 1e5 ? 3 : 2) + " s" : +v.toPrecision(2) + " ms");
const short = (v) => (v >= 1e4 && v < 1e5 ? rounded(v) : bytes(v));
const rungs = (g) => (g.core === "classical" ? "–" : g.core + " / " + (g.machinery ?? "–"));

export default figure({ alt: "At 17 of 25, for each main design: total bytes sent and, for most rows, bytes after the message, corrupt parties tolerated, online rounds, local time and rungs of assumptions. Graupel and the forms of Moulin send about the same after the message, and differ by a factor of up to 170 in total. With eight corrupt parties Frazil, Pingo, Serac, Nunatak on cores and Yedoma send tens of kilobytes. With twelve and helpers Pingo sends 57 kilobytes, and Moulin and Gyre megabytes. With sixteen and no helpers, Graupel sends 20 kilobytes and Moulin megabytes. A last group holds forms of Glaze and Rime that meet weaker goals." }, (f) => {
  const l = 150, r = 392, lo = Math.log10(25), hi = Math.log10(2e7), px = (v) => l + (r - l) * (Math.log10(v) - lo) / (hi - lo), col = { f: 456, rounds: 496, work: 548, rungs: 601 };
  const head = 44, row = 32, rules = []; let y = head + 18, top = head + 12;
  f.text(px(1e4), 20, "bytes sent by a party for one signature", { size: SIZE.small, weight: 500, anchor: "middle" });
  f.text(col.f, head, "$f$", { size: SIZE.small, anchor: "middle" });
  for (const k of ["rounds", "work", "rungs"]) f.text(col[k], head, k, { size: SIZE.min, weight: 500, anchor: "middle" });
  const cellText = (x, s, o = {}) => f.text(x, y, s, { size: SIZE.min, anchor: "middle", ...o });
  for (const [name, rows] of GROUPS) {
    f.line([20, y], [624, y], { stroke: "rule", sw: 1, layer: "back" }); rules.push([top, y]); y += 16; f.text(20, y, name, { size: SIZE.min, color: "ink2" }); top = y + 11; y += 27;
    for (const [id, label, fam] of rows) { const d = D[id], ours = fam !== "classical", c = ours ? fam : "ink2", x1 = px(d.bytes.value), x0 = d.online && px(d.online.value);
      f.text(/^with /.test(label) ? 32 : 20, y, label, { size: SIZE.small, weight: 600, tone: ours ? fam : undefined, color: "ink2", halo: true });
      if (d.online && x1 - x0 > 4) f.rect(x0, y - 4, x1 - x0, 8, { fill: c, r: 0, sw: 0, opacity: 0.3 });
      f.marker(x1, y, fam === "list" ? "published" : fam, { r: 6.5, hollow: d.bytes.how !== "measured", edge: "bg" });
      if (d.online && x1 - x0 > 4) f.rect(x0 - 2.5, y - 10, 5, 20, { fill: c, stroke: "bg", r: 1, sw: 1, layer: "top" });
      f.text(x1 + 13, y, short(d.bytes.value), { size: SIZE.min, halo: true });
      cellText(col.f, String(d.f), { weight: d.f === 16 ? 700 : 400, color: d.f === 16 ? "ink" : "ink2" });
      cellText(col.rounds, String(+d.rounds.value.toPrecision(2)));
      cellText(col.work, time(d.work.value));
      cellText(col.rungs, rungs(d.rung), { color: d.rung.core === "classical" ? "ink3" : "ink" });
      y += row; }
    y -= 12; }
  rules.push([top, y]);
  [1e2, 1e3, 1e4, 1e5, 1e6, 1e7].forEach((t, i) => { for (const [a, b] of rules) f.line([px(t), a], [px(t), b], { stroke: "rule", sw: 1, layer: "back" }); if (i % 2 === 0) f.text(px(t), head, bytes(t), { size: SIZE.min, color: "ink2", anchor: "middle" }); });
  f.line([20, y], [624, y], { stroke: "rule", sw: 1, layer: "back" }); y += 22;
  f.rect(22, y - 8, 3, 16, { fill: "ink2", r: 1, sw: 0 }); f.text(34, y, "after the message", { size: SIZE.small, color: "ink2" });
  f.rect(182, y - 4, 24, 8, { fill: "ink2", r: 0, sw: 0, opacity: 0.3 }); f.text(214, y, "ahead of it", { size: SIZE.small, color: "ink2" });
  y += 24; f.legend(20, y - 9, 600, [["filled", "measured, most at the design's pass rate"], ["hollow", "computed or estimated"]]);
  ["Times of Frazil, robust Frazil, Serac, Yedoma and Nunatak on cores are on AES.", "Graupel ran on a dealt key.", "$^{\\ast}$ a first signature, without the set-up and the work on the set's key (on 65, a dealt key,", "checked for listed sets); parties keep records and count set-ups", "$^{\\dagger}$ the weaker notion of signing; restarts end the key", "$^{\\ddagger}$ the weaker notion, under a proof for $2^{44}$ attempts of each party", "87: ML-DSA-87's verifier and the narrower key, at or above ML-DSA-65's level (estimated)"]
    .forEach((s, i) => f.text(/^checked/.test(s) ? 31 : 20, y + 27 + 20 * i, s, { size: SIZE.min, color: "ink2" }));
});
