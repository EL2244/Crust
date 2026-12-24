import { figure } from "./kit.mjs";
import { SIZE } from "./theme.mjs";

// Variance of the rest that a signer's test reads, in units of what the hidden part keeps given all estimates.
// 3 of 25 and 3 of 64: the worst pair of party and signer set; 17 of 25: all holder sets. Reference values: 1 with exactly T signers and T - 1 corrupt, 1/(T - f) on the ramp.
const rows = [
  { head: "3 of 25, two corrupt", none: 38, pairs: 5.8, groups: 2.72, floor: 1 },
  { head: "3 of 64, two corrupt", none: 235, pairs: 14.4, groups: 3.27, floor: 1 },
  { head: "17 of 25, eight corrupt", none: 0.84, pairs: 0.165, groups: 0.139, floor: 1 / 9 },
];

export default figure({ alt: "On a log scale, the variance that a signer's test must hide. With two of three signers corrupt, it falls from 38 and 235 without estimates to about 3 with group estimates, three times the lower bound of 1. With eight of 25 corrupt on a ramp key, pair estimates take it from 0.84 to 0.165 and triples to 0.139, against one ninth for a key with no spare parties." }, (f) => {
  const x0 = 40, x1 = 610, lo = Math.log10(0.06), hi = Math.log10(400), px = (v) => x0 + (x1 - x0) * (Math.log10(v) - lo) / (hi - lo);
  const tone = f.tone("secret"), top = 20, step = 112;
  rows.forEach((r, k) => {
    const y = top + k * step + 58;
    f.text(x0, top + k * step + 8, r.head, { size: SIZE.small, weight: 600, v: "top", halo: true });
    f.line([x0, y], [x1, y], { stroke: "rule", sw: 1, layer: "back" });
    f.line([px(r.floor), y - 16], [px(r.floor), y + 16], { stroke: "ink", sw: 2.25, dash: "4 3" });
    f.arrow([px(r.none) - 9, y], [px(k === 2 ? r.pairs : r.groups) + 11, y], { tone: "secret", bend: 0 });
    f.circle(px(r.none), y, 7, { stroke: "secret", sw: 2, fill: "bg" });
    f.circle(px(r.pairs), y, 7, { stroke: "secret", sw: 2, fill: "bg" }); f.circle(px(r.pairs), y, 3, { fill: "secret" });
    f.circle(px(r.groups), y, 7, { stroke: "secret", sw: 2, fill: "secret" });
    f.text(px(r.none), y - 14, String(r.none), { size: SIZE.min, weight: 600, tone: "rime", anchor: "middle", v: "bottom", halo: true });
    f.text(px(r.pairs), y - 14, String(r.pairs), { size: SIZE.min, weight: 600, tone: "rime", anchor: "middle", v: "bottom" });
    f.text(px(r.groups), y + 14, String(r.groups), { size: SIZE.min, weight: 600, tone: "rime", anchor: k === 2 ? "start" : "middle", v: "top" });
  });
  const yb = top + 3 * step + 16;
  for (const t of [0.1, 1, 10, 100]) {
    f.line([px(t), top + 30], [px(t), yb - 6], { stroke: "rule", sw: 1, layer: "back" });
    f.text(px(t), yb, String(t), { size: SIZE.min, color: "ink2", anchor: "middle", v: "top" });
  }
  f.text((x0 + x1) / 2, yb + 24, "variance that the test reads, in units of the hidden part", { size: SIZE.small, weight: 500, anchor: "middle", v: "top" });
  const yl = yb + 62;
  f.circle(x0 + 7, yl, 6, { stroke: "secret", sw: 2, fill: "bg" }); f.note(x0 + 20, yl, "no estimates");
  f.circle(x0 + 150, yl, 6, { stroke: "secret", sw: 2, fill: "bg" }); f.circle(x0 + 150, yl, 2.6, { fill: "secret" }); f.note(x0 + 163, yl, "pairs");
  f.circle(x0 + 230, yl, 6, { stroke: "secret", sw: 2, fill: "secret" }); f.note(x0 + 243, yl, "groups; on the ramp, triples");
  f.line([x0 + 3, yl + 22], [x0 + 3, yl + 42], { stroke: "ink", sw: 2.25, dash: "4 3" }); f.note(x0 + 20, yl + 32, "1: lower bound with $T - 1$ corrupt; 1/9: a ramp with no spare parties");
});
