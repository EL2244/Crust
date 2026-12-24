import { figure } from "./kit.mjs";
import { ring, curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Local conversion in three steps. First, the parties' shares of a ciphertext's phase add up, modulo 1, to the plaintext plus a tiny error. Second, each party adds Gaussian noise far wider than that error, so the sum looks the same with and without it. Third, zero-sum masks make each message uniform alone, and cancel in the sum." }, (f) => {
  const tau = 2 * Math.PI, at = (cx, cy, t, r) => [cx + r * Math.sin(tau * t), cy - r * Math.cos(tau * t)];
  const num = (y, k, s) => { f.circle(32, y, 12, { stroke: "ink2" }); f.text(32, y, k, { anchor: "middle", size: 15, weight: 600 }); f.text(54, y, s, { weight: 600 }); };

  num(32, "a", "Shares add up to the phase");
  const cx = 190, cy = 190, R = 108, m = 7 / 24, end = m + 0.017;
  f.circle(cx, cy, R, { stroke: "rule", sw: 8 });
  for (let i = 0; i < 24; i++) f.line(at(cx, cy, i / 24, R - 7), at(cx, cy, i / 24, R + 7), { stroke: "ink3", sw: 1.2 });
  f.text(cx, cy - R - 12, "$0$", { anchor: "middle", v: "bottom", size: 15, color: "ink2" });
  const cuts = [0, 0.62, 0.97, 1 + end], rad = (t) => 34 + (R - 16 - 34) * t / (1 + end);
  for (let i = 0; i < 3; i++) {
    const a = cuts[i] + (i ? 0.012 : 0), b = cuts[i + 1] - 0.012, pts = curve((t) => t, a, b, 60).map(([t]) => at(cx, cy, t, rad(t)));
    f.poly(pts.slice(0, -2), { open: true, stroke: "secret", sw: 3 });
    f.arrow(pts[pts.length - 4], at(cx, cy, cuts[i + 1], rad(cuts[i + 1])), { tone: "secret", sw: 2.4, gap: 0 });
  }
  f.circle(...at(cx, cy, 0, rad(0)), 3.5, { fill: "secret" });
  f.text(cx + 10, cy + 12, T`$\varphi^{(1)}$`, { anchor: "middle", tone: "secret" });
  f.text(cx - 36, cy - 14, T`$\varphi^{(2)}$`, { anchor: "middle", tone: "secret" });
  f.text(cx + 36, cy - 50, T`$\varphi^{(3)}$`, { anchor: "middle", tone: "secret" });
  f.line(at(cx, cy, m, R - 9), at(cx, cy, m, R + 9), { stroke: "ink", sw: 2.2 });
  f.text(...at(cx, cy, m - 0.012, R + 16), T`$x/P^4$`, { size: 15 });
  const p = at(cx, cy, end, R); f.circle(...p, 6, { fill: "encrypted", stroke: "bg", sw: 1.5, layer: "top" });
  const ct = f.value(482, 104, T`$\mathsf{ct} = \mathsf{Enc}(x)$`, "encrypted");
  const sh = f.value(482, 178, T`$\varphi^{(i)}$ from $\mathsf{ct}$ and $\mathsf{ok}^{(i)}$`, "secret");
  f.arrow(ct.bottom, sh.top, { label: "linear, local", side: "right" });
  const sum = f.text(482, 254, T`$\sum_i \varphi^{(i)} = x/P^4 + e \pmod 1$`, { anchor: "middle" });
  f.arrow([sum.l - 6, sum.cy - 4], [p[0] + 8, p[1] + 3], { bend: -0.12, tone: "encrypted" });

  num(338, "b", "Noise hides the error");
  const y0 = 462, mx = 320, s = 74, H = 92, e = 7, g = (c) => curve((x) => y0 - H * Math.exp(-((x - c) ** 2) / (2 * s * s)), 70, 570, 120);
  f.poly([[70, y0], ...g(mx), [570, y0]], { fill: "secret", sw: 0, opacity: 0.14 });
  f.poly(g(mx), { open: true, stroke: "secret", sw: 2 }); f.poly(g(mx + e), { open: true, stroke: "encrypted", sw: 2, dash: "5 4" });
  f.line([60, y0], [580, y0], { stroke: "ink3" });
  f.line([mx, y0 - 6], [mx, y0 + 6], { stroke: "secret", sw: 2 }); f.line([mx + e, y0 - 6], [mx + e, y0 + 6], { stroke: "encrypted", sw: 2 });
  f.text(mx - 4, y0 + 10, "plaintext", { anchor: "end", v: "top", size: 15, tone: "secret" }); f.text(mx + e + 4, y0 + 10, T`plaintext $+\ e$`, { v: "top", size: 15, tone: "encrypted" });
  f.note(430, y0 - 66, "honest noise");

  num(530, "c", "Masks leave only the sum");
  const ry = 600, r = 32, X = [96, 226, 356];
  X.forEach((x, i) => { ring(f, { cx: x, cy: ry, r, arcs: [{ from: 0, to: 1, role: "secret" }], marks: [{ at: [0.13, 0.71, 0.46][i] }] });
    f.text(x + (i < 2 ? 65 : 80), ry, i < 2 ? "$+$" : "$=$", { anchor: "middle", size: 21 }); });
  f.brace([X[0] - r - 6, ry + r + 8], [X[2] + r + 6, ry + r + 8], T`$\varphi^{(i)}$ + noise + mask: each uniform alone`);
  const o = ring(f, { cx: 516, cy: ry, r, arcs: [{ from: m - 0.085, to: m + 0.085, role: "public" }], marks: [{ at: m + 0.012 }] });
  f.text(516, o.b + 33, "plaintext + noise", { anchor: "middle", v: "top", size: 15, tone: "public" });
});
