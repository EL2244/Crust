import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Five parties share a secret on a parabola, and two are corrupt. Adding a parabola that vanishes at the corrupt points moves the secret and the honest shares. The pads between honest parties move back, so every message stays the same." }, (f) => {
  const X = (t) => 96 + t * 95, Y = (v) => 216 - v * 27, corrupt = [2, 4];
  const g = (t) => 2.2 + 1.9 * t - 0.27 * t * t, d = (t) => 0.5 * (t - 2) * (t - 4), h = (t) => g(t) + d(t);
  f.line([X(0), Y(7.2)], [X(0), Y(0.6)], { stroke: "ink3", sw: 1, dash: "3 4" });
  f.line([X(-0.3), Y(0.6)], [X(5.35), Y(0.6)], { stroke: "ink3", sw: 1 });
  f.poly(curve(g, 0, 5.25).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "shared", sw: 2.25 });
  f.poly(curve(h, 0, 5.25).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "shared", sw: 1.9, dash: "6 4" });
  f.circle(X(0), Y(g(0)), 6, { fill: "bg", stroke: "shared", sw: 2.25, layer: "top" }); f.circle(X(0), Y(h(0)), 6, { fill: "bg", stroke: "shared", sw: 2.25, layer: "top" });
  f.text(X(0) - 12, Y(g(0)), "$x$", { anchor: "end", tone: "shared" }); f.text(X(0) - 12, Y(h(0)), "$x'$", { anchor: "end", tone: "shared" });
  f.arrow([X(0), Y(g(0))], [X(0), Y(h(0))], { gap: 9, color: "ink" });
  const r1 = Y(0.6) + 66, r2 = r1 + 38, r3 = r2 + 44;
  f.text(20, r1, "share", { size: 15, color: "ink2" }); f.text(20, r2, "pad", { size: 15, color: "ink2" }); f.text(20, r3, "message", { size: 15, weight: 600 });
  f.line([20, (r2 + r3) / 2 - 2], [X(5.35), (r2 + r3) / 2 - 2], { stroke: "ink3", sw: 1 });
  for (const i of [1, 2, 3, 4, 5]) {
    const bad = corrupt.includes(i);
    f.party(X(i), Y(0.6) + 26, String(i), { r: 13, corrupt: bad, size: 14 });
    if (bad) { f.circle(X(i), Y(g(i)), 6.5, { fill: "ink", layer: "top" }); f.text(X(i), r1, "stays", { anchor: "middle", size: 15, color: "ink2" }); f.text(X(i), r2, "stays", { anchor: "middle", size: 15, color: "ink2" }); }
    else { f.circle(X(i), Y(g(i)), 6, { fill: "secret", layer: "top" }); f.circle(X(i), Y(h(i)), 6, { fill: "bg", stroke: "secret", sw: 2, layer: "top" });
      if (Math.abs(d(i)) > 1) f.arrow([X(i), Y(g(i))], [X(i), Y(h(i))], { gap: 9, tone: "secret" });
      f.text(X(i), r1, "moves", { anchor: "middle", size: 15, tone: "secret" }); f.text(X(i), r2, "moves back", { anchor: "middle", size: 15, tone: "secret" }); }
    f.text(X(i), r3, "same", { anchor: "middle", size: 15, tone: "public", weight: 600 });
  }
  f.text(X(0), Y(0.6) + 26, "$0$", { anchor: "middle", size: 15, color: "ink2" });
});
