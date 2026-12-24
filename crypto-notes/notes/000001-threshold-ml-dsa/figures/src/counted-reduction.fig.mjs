import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Above: a reduction is four small programs around the adversary. Three are charged in steps, and the one that answers hash queries is charged as a circuit. Below: counting lifts the bound by a factor and flattens it to a plateau for weak adversaries." }, (f) => {
  // The reduction around the adversary.
  f.rect(20, 74, 600, 262, { fill: "panel", stroke: "ink2", r: 10, layer: "back" });
  const inst = f.value(95, 30, "instance", "public"), H = f.step(320, 30, "$H$", { w: 70 }), out = f.value(545, 30, "solution", "public");
  const a = f.party(320, 204, T`$\mathcal{A}$`, { r: 32, corrupt: true, size: 20 });
  const start = f.step(95, 204, "start", { w: 110, tone: "stock" }), fin = f.step(545, 204, "finish", { w: 110, tone: "stock" });
  const q = f.step(320, 110, "query", { w: 120 }), m = f.step(320, 298, "message", { w: 120, tone: "stock" });
  f.arrow(inst.bottom, start.top); f.arrow(start.right, a.left, { gap: 7 }); f.arrow(a.right, fin.left, { gap: 7 }); f.arrow(fin.top, out.bottom);
  f.arrow(q.bottom, a.top, { both: true, gap: 6 }); f.arrow(a.bottom, m.top, { both: true, gap: 6 }); f.arrow(H.bottom, q.top, { both: true });
  f.text(q.r + 12, q.cy, T`a circuit, factor $r_H$`, { size: 15 });
  f.text(m.r + 12, m.cy, T`shaded: $t_{\mathcal{B}}$ steps in all`, { size: 15 });
  f.note(34, 316, T`$\mathcal{B}$, of length $\lvert\mathcal{B}\rvert$`);

  // What the count does to a bound, on logarithmic axes.
  const X = 70, Y = 606, W = 540, Hh = 230, px = (u) => X + W * u, py = (v) => Y - Hh * v;
  f.arrow([X, Y], [X + W + 8, Y], { gap: 0 }); f.arrow([X, Y], [X, Y - Hh - 8], { gap: 0 });
  f.note(X + W, Y + 8, T`adversary's work $W$`, { anchor: "end", v: "top" });
  f.note(42, Y - Hh / 2, "bound on forgery", { rotate: -90, anchor: "middle" });
  f.line([px(0.06), py(0.02)], [px(0.98), py(0.86)], { stroke: "ink3", dash: "5 4", sw: 1.8 });
  const s = (0.86 - 0.02) / (0.98 - 0.06), lift = 0.12, flat = 0.4, pts = [];
  for (let i = 0; i <= 60; i++) { const u = 0.02 + 0.96 * i / 60, v = 0.02 + s * (u - 0.06) + lift, k = 26; pts.push([px(u), py(Math.log(Math.exp(k * v) + Math.exp(k * flat)) / k)]); }
  f.poly(pts, { open: true, stroke: "ink", sw: 2.6 });
  f.text(px(0.04), py(flat) - 10, T`plateau $t_{\mathcal{B}} / 2^{\lambda}$`, { size: 15, v: "bottom" });
  const u = 0.8, v0 = 0.02 + s * (u - 0.06);
  f.arrow([px(u), py(v0)], [px(u), py(v0 + lift)], { gap: 2, color: "ink" });
  f.text(px(u) + 10, py(v0) + 14, T`$\log_2 r_H$`, { size: 15 });
  f.note(px(0.44), py(0.2), T`uncounted: $W / 2^{\lambda}$`);
  f.text(px(0.66), py(0.8), T`counted: $(r_H W + t_{\mathcal{B}}) / 2^{\lambda}$`, { size: 15, anchor: "end" });
});
