import { figure, SIZE } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";

// M = 1.7. Left: the plain test. Right: release under a e^theta, move above 1 - b e^-theta, at a = b = 1 / (M + 1 / M).
const M = 1.7, L = Math.log(M), a = 1 / (M + 1 / M);
export default figure({ alt: "Two squares with the score across and a uniform number upward. The plain test releases under a rising curve and drops the rest. With moves, a lower curve releases, a curve from the top moves the nonce, and a thin gap drops it." }, (f) => {
  const panel = (x, title, rel, mov) => {
    const p = plot(f, { x, y: 44, w: 300, h: 300, left: 34, bottom: 52, grid: false,
      X: { min: -L, max: L, ticks: [], label: "score $\\theta$, from $-\\ln M$ to $\\ln M$" }, Y: { min: 0, max: 1, ticks: [0, 1], label: "$U$" } });
    const { px, py, area } = p, P = (pts) => pts.map(([u, v]) => [px(u), py(v)]);
    f.poly(P([[-L, 0], ...curve(rel, -L, L), [L, 0]]), { fill: "public", sw: 0, opacity: 0.3 });
    f.poly(P(curve(rel, -L, L)), { open: true, stroke: "public", sw: 2.2 });
    if (mov) {
      f.poly(P([[-L, 1], ...curve(mov, -L, L), [L, 1]]), { fill: "shared", sw: 0, opacity: 0.25 });
      f.poly(P(curve(mov, -L, L)), { open: true, stroke: "shared", sw: 2.2, dash: "6 4" });
    }
    f.line([area.l, py(1)], [area.r, py(1)], { stroke: "ink3", sw: 1 });
    f.line([area.r, py(0)], [area.r, py(1)], { stroke: "ink3", sw: 1 });
    f.text((area.l + area.r) / 2, 24, title, { anchor: "middle", weight: 600, size: SIZE.label });
    return p;
  };
  const A = panel(10, "plain test", (t) => Math.exp(t) / M), B = panel(330, "with moves", (t) => a * Math.exp(t), (t) => 1 - a * Math.exp(-t));
  f.text(A.px(0.1), A.py(0.25), "release 0.59", { anchor: "middle", weight: 600, tone: "public", size: SIZE.small });
  f.text(A.px(-0.18), A.py(0.8), "drop 0.41", { anchor: "middle", weight: 600, color: "ink2", size: SIZE.small });
  f.text(B.px(0.16), B.py(0.16), "release 0.44", { anchor: "middle", weight: 600, tone: "public", size: SIZE.small });
  f.text(B.px(-0.16), B.py(0.81), "move 0.44", { anchor: "middle", weight: 600, tone: "shared", size: SIZE.small });
  f.text(B.px(0.3), B.py(0.39), "drop 0.13", { anchor: "middle", weight: 600, color: "ink2", size: SIZE.small });
  f.arrow([B.px(0.22), B.py(0.44)], [B.px(0.1), B.py(0.545)], { color: "ink2", gap: 0, sw: 1.4 });
});
