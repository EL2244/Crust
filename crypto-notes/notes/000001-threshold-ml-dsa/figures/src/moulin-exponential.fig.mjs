import { figure, SIZE } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";

// Units: theta has coefficient 1. The range of E and the window are those of the parameters for up to 40 signers.
const top = 4.655, lo = 0.473, hi = 3.777, th = 0.4, C = 1.0108;
export default figure({ alt: "The density of the exponential noise E and the density of theta plus E. Inside the window the second curve is the first one times e to the theta, at every point." }, (f) => {
  const e = (x) => C * Math.exp(-x), s = (x) => C * Math.exp(th - x);
  const p = plot(f, { x: 20, y: 20, w: 600, h: 330, left: 14, bottom: 56,
    X: { min: -0.15, max: 5.3, ticks: [0, 1, 2, 3, 4, 5], label: "value $x$" },
    Y: { min: 0, max: 1.2, ticks: [], label: "density" },
    bands: [{ x0: lo, x1: hi, tone: "public" }] });
  const { px, py, area } = p, P = (pts) => pts.map(([x, y]) => [px(x), py(y)]);
  f.poly(P([[lo, 0], ...curve(s, lo, hi), [hi, 0]]), { fill: "shared", sw: 0, opacity: 0.2 });
  f.poly(P([[lo, 0], ...curve(e, lo, hi), [hi, 0]]), { fill: "ink3", sw: 0, opacity: 0.3 });
  f.poly(P([[0, 0], ...curve(e, 0, top), [top, 0]]), { open: true, stroke: "ink2", sw: 2, dash: "5 4" });
  f.poly(P([[th, 0], ...curve(s, th, top + th), [top + th, 0]]), { open: true, stroke: "shared", sw: 2.5 });
  for (const x of [lo, hi]) f.line([px(x), area.t], [px(x), area.b], { stroke: "public", sw: 1.5 });
  f.text(px((lo + hi) / 2), area.t + 14, "public window $[W_{lo}, W_{hi})$", { size: SIZE.small, tone: "public", weight: 600, anchor: "middle" });
  f.arrow([px(0), py(C) - 10], [px(th), py(C) - 10], { tone: "shared", gap: 0, sw: 1.8 });
  f.text(px(th / 2), py(C) - 18, "$\\theta$", { anchor: "middle", v: "bottom", tone: "shared" });
  for (const x of [0.85, 1.6]) { f.arrow([px(x), py(e(x))], [px(x), py(s(x))], { color: "ink", gap: 1.5, sw: 1.4 }); }
  f.text(px(0.85) + 12, py(s(0.85)) - 8, "$\\times\\, e^{\\theta}$", { size: SIZE.label });
  f.text(px(1.6) + 12, py(s(1.6)) - 8, "$\\times\\, e^{\\theta}$", { size: SIZE.label });
  f.text(px(1.98), py(0.62), "$\\theta + E$ has density $e^{\\theta}e^{-x}$", { tone: "shared", size: SIZE.small, weight: 600 });
  f.line([px(1.64), py(0.62)], [px(1.9), py(0.62)], { stroke: "shared", sw: 2.5 });
  f.text(px(1.98), py(0.74), "$E$ has density $e^{-x}$", { color: "ink2", size: SIZE.small, weight: 600 });
  f.line([px(1.64), py(0.74)], [px(1.9), py(0.74)], { stroke: "ink2", sw: 2, dash: "5 4" });
});
