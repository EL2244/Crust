import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "An encrypted residue modulo 769 falls in one of 32 intervals, which gives five bits, or in the leftover range, which is flagged and skipped. The bits are lifted and add up to an exact integer x. Rescaling puts x beside a multiple of 1/m for any modulus m, and smudging noise covers the gap." }, (f) => {
  // A residue modulo 769: 32 cells of 23, and the arc of 33 round zero.
  const cx = 118, cy = 118, r = 72, at = (t, R) => [cx + R * Math.sin(2 * Math.PI * t), cy - R * Math.cos(2 * Math.PI * t)];
  const arc = (a, b, role, sw) => f.path("M" + at(a, r) + "A" + r + " " + r + " 0 " + (b - a > 0.5 ? 1 : 0) + " 1 " + at(b, r), { stroke: role, sw, cap: "butt" });
  const e = 16.5 / 769;
  arc(e, 1 - e, "encrypted", 12); arc(-e, e, "ink", 12);
  for (let i = 0; i <= 32; i++) { const t = e + i * 23 / 769; f.line(at(t, r - 7), at(t, r + 7), { stroke: "bg", sw: 1.6, layer: "top" }); }
  f.text(cx, cy, T`a residue` + "\n" + T`mod $P = 769$`, { size: 15, anchor: "middle" });
  const p = at(e + 8.5 * 23 / 769, r); f.circle(p[0], p[1], 5.5, { fill: "ink", stroke: "bg", sw: 1.6, layer: "top" });
  const flag = f.value(300, 26, "flag: skip the slot", "public", { anchor: "start" });
  f.arrow(at(0.012, r + 9), flag.left, { bend: -0.18 });
  const bits = f.value(300, p[1], T`five bits mod $P$`, "encrypted", { anchor: "start" });
  f.arrow([p[0] + 8, p[1]], bits.left, { label: "its interval" });
  const cmp = f.step(560, p[1], T`compare`, { hard: O.rounding });
  f.arrow(bits.right, cmp.left);
  const w1 = f.value(560, 26, T`$\mathbf{w}_1$`, "public");
  f.arrow(cmp.top, w1.bottom);
  // The lift and the sum.
  const lift = f.step(bits.cx, 206, "lift: three short polynomials", { hard: true });
  f.arrow(bits.bottom, lift.top);
  const x = f.value(bits.cx, 282, T`$x = \sum 2^i b_i$, exact mod $P^{11}$`, "encrypted");
  f.arrow(lift.bottom, x.top);
  // The reading modulo m.
  const y = 430, step = 80, gap = 11, g = x.cx + gap, X0 = g - 4 * step, X1 = g + 2.7 * step;
  f.line([X0 - 14, y], [X1 + 14, y], { stroke: "ink3", sw: 1.4 });
  for (let i = 0; i <= 6; i++) f.line([X0 + i * step, y - 9], [X0 + i * step, y + 9], { stroke: i === 4 ? "ink" : "ink3", sw: i === 4 ? 2.2 : 1.4 });
  const c = g - gap, pts = []; for (let u = -38; u <= 38; u += 2) pts.push([c + u, y - 58 * Math.exp(-u * u / (2 * 13 * 13))]);
  f.poly(pts, { fill: "shared", stroke: "shared", sw: 1.2, opacity: 0.35 });
  f.circle(c, y, 5.5, { fill: "encrypted", stroke: "bg", sw: 1.6, layer: "top" });
  f.arrow(x.bottom, [c, y - 64], { label: T`scale by $k_m/P^{11}$, for any modulus $m$`, side: "left" });
  f.text(c - 46, y - 40, "smudging noise", { size: 15, anchor: "end" });
  f.text(g + 6, y + 24, T`$x j_m/m$`, { size: 15, anchor: "start" });
  f.text(c - 6, y + 24, T`gap $x/mP^{11}$`, { size: 15, anchor: "end" });
  f.note(X1 + 14, y + 24, T`grid of $1/m$`, { anchor: "end" });
});
