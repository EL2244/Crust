import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The assumptions by rung, with arrows for reductions." }, (f) => {
  const edges = [14, 104, 214, 392, 452, 512];
  ["1", "2", "3", "4a", "4b"].forEach((k, i) => { if (i % 2 === 0) f.panel(20, edges[i], 600, edges[i + 1] - edges[i], { r: 8 }); f.circle(46, (edges[i] + edges[i + 1]) / 2, 15, { fill: "bg", stroke: "ink", sw: 2 }); f.text(46, (edges[i] + edges[i + 1]) / 2, k, { anchor: "middle", weight: 700, size: 15 }); });
  const o = { size: 15 }, s = { ...o, tone: "stock" };
  const nma = f.step(290, 59, "key-only forgery", s), euf = f.step(505, 59, "ML-DSA unforgeable", s); f.note(140, 59, "ML-KEM, SHA-3", { anchor: "middle" });
  const mlwe = f.step(215, 168, T`MLWE, $U[-4,4]$`, s), st = f.step(385, 168, "SelfTargetMSIS", s), sis = f.step(545, 168, "MSIS", s);
  f.arrow(euf.left, nma.right, { both: true });
  const j = [290, 126]; f.arrow(j, nma.bottom, { gap: 2 }); f.circle(j[0], j[1], 3.5, { fill: "ink2" });
  f.line(j, mlwe.at(0.7, 0), { stroke: "ink2" }); f.line(j, st.at(0.3, 0), { stroke: "ink2" }); f.note(j[0] + 10, j[1] - 12, "both");
  f.arrow(sis.top, euf.at(0.72, 1)); f.note(sis.cx - 12, 124, "strong form", { anchor: "end" });
  const sum = f.step(160, 268, "standard piece + anything", o), wide = f.step(345, 268, T`Gaussian, $\sigma \gtrsim 6$`, o);
  const hint = f.step(420, 355, "Hint-MLWE", o), nar = f.step(520, 268, "narrower secrets", { ...o, dash: "4 3" }); f.step(160, 355, "other sizes", { ...o, dash: "4 3" });
  f.arrow(mlwe.at(0.25, 1), sum.top, { sw: 3, color: "ink" }); f.arrow(mlwe.at(0.8, 1), wide.at(0.35, 0), { sw: 3, color: "ink" });
  f.note(sum.cx - 8, 232, "exact", { anchor: "end" }); f.note(wide.cx - 8, 232, "up to a ratio");
  f.arrow(wide.at(0.65, 1), hint.at(0.25, 0)); f.arrow(nar.at(0.35, 1), hint.at(0.8, 0)); f.note(428, 312, "or", { anchor: "middle" });
  f.note(90, 422, "ring-LWE, LWR, forms of LPN, ring-SIS, SIS on bits"); f.note(90, 482, "circular security, a hash inside a circuit");
});
