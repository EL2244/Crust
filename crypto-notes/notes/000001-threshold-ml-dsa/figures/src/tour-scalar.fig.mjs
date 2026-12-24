import { figure, SIZE, OBSTACLE as O } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// Units: theta has coefficient 1. The window, the range of E and the modulus P are to scale for up to 40 signers.
// The shift theta is drawn about eight times its standard deviation, and the ring has 24 cells in place of 120.
const top = 4.655, lo = 0.473, hi = 3.777, P = 5.8127, th = 0.4, K = 24;
export default figure({ alt: "Top: the standard tests 2,816 secret coefficients, while a Gaussian nonce needs one number theta, linear in two products made ahead once the challenge is public. Lower left: shifting an exponential density by theta multiplies it by e to the theta inside a fixed window. Lower right: the opened value v admits an arc of cells, and the accept bit is 1 when the hidden mask r lies in an admitted cell." }, (f) => {
  const step = (x, y, s) => f.text(x, y, s, { weight: 600 });

  // One number.
  f.panel(12, 12, 616, 184);
  step(28, 36, "A Gaussian nonce needs one number");
  // One dot for each coefficient: eleven polynomials of four rows of 64, five for the response and six for the low bits.
  let d = ""; const gx = 30, gy = 62, gw = 192;
  for (let r = 0; r < 44; r++) d += "M" + gx + " " + (gy + r * 1.8 + Math.floor(r / 4) * 1.2 + (r >= 20 ? 4 : 0)).toFixed(1) + "h" + gw;
  f.path(d, { stroke: "secret", sw: 1.2, dash: "2 1", cap: "butt" });
  f.badge(gx + gw + 2, gy - 2, O.reject);
  f.note(gx + gw / 2, 176, "FIPS 204: 2,816 secret tests", { anchor: "middle" });
  f.arrow([gx + gw + 12, 108], [278, 108], { sw: 2 });
  const u = f.value(352, 84, T`$[\bar{\mathbf{y}}\mathbf{s}^\ast]$`, "shared", { w: 112 }), g = f.value(352, 134, T`$[\mathbf{s}\mathbf{s}^\ast]$`, "shared", { w: 112 });
  f.note(352, 176, "made ahead", { anchor: "middle", tone: "shared" });
  const t = f.value(572, 109, T`$[\theta]$`, "shared", { size: 20 });
  f.arrow([u.r + 7, u.cy], [t.l, t.cy - 6], { tone: "shared" }); f.arrow([g.r + 7, g.cy], [t.l, t.cy + 6], { tone: "shared" });
  f.text(474, 72, T`$\langle c, \cdot\rangle$`, { anchor: "middle", tone: "public" }); f.text(474, 148, T`$\langle cc^\ast, \cdot\rangle$`, { anchor: "middle", tone: "public" });
  f.note(522, 176, "linear once $c$ is public", { anchor: "middle", tone: "public" });

  // The shifted exponential.
  const Y = 208, H = 344;
  f.panel(12, Y, 302, H); step(28, Y + 24, "A shift scales the density");
  const L = 34, R = 298, B = Y + 270, A = Y + 68, px = (x) => L + (R - L) * x / 5.2, py = (y) => B - (B - A) * y / 1.1, Pp = (pts) => pts.map(([x, y]) => [px(x), py(y)]);
  const e = (x) => Math.exp(-x), s = (x) => Math.exp(th - x);
  f.rect(px(lo), A - 12, px(hi) - px(lo), B - A + 12, { fill: f.tone("public").fill, r: 0 });
  for (const x of [lo, hi]) f.line([px(x), A - 12], [px(x), B], { stroke: "public", sw: 1.5 });
  f.poly(Pp([[lo, 0], ...curve(s, lo, hi), [hi, 0]]), { fill: "shared", sw: 0, opacity: 0.22 });
  f.poly(Pp([[lo, 0], ...curve(e, lo, hi), [hi, 0]]), { fill: "ink3", sw: 0, opacity: 0.3 });
  f.poly(Pp([[0, 0], ...curve(e, 0, top), [top, 0]]), { open: true, stroke: "ink2", sw: 2, dash: "5 4" });
  f.poly(Pp([[th, 0], ...curve(s, th, top + th), [top + th, 0]]), { open: true, stroke: "shared", sw: 2.5 });
  f.line([L - 6, B], [R, B], { stroke: "ink3" });
  f.text(px((lo + hi) / 2) + 8, A + 2, "public window", { size: SIZE.small, tone: "public", weight: 600, anchor: "middle" });
  for (const x of [0.9, 1.7]) f.arrow([px(x), py(e(x))], [px(x), py(s(x))], { color: "ink", gap: 1.5, sw: 1.4 });
  f.text(px(0.9) + 10, py(s(0.9)) - 10, T`$\times\, e^{\theta}$`); f.text(px(1.7) + 10, py(s(1.7)) - 10, T`$\times\, e^{\theta}$`);
  f.arrow([px(0), B + 12], [px(th), B + 12], { tone: "shared", gap: 0, sw: 1.8 }); f.text(px(th) + 6, B + 13, T`$\theta$`, { tone: "shared" });
  f.line([110, B + 24], [132, B + 24], { stroke: "ink2", sw: 2, dash: "5 4" }); f.text(140, B + 24, "hidden noise $E$", { size: SIZE.small, color: "ink2" });
  f.line([110, B + 48], [132, B + 48], { stroke: "shared", sw: 2.5 }); f.text(140, B + 48, T`$\theta + E$`, { size: SIZE.small, tone: "shared" });

  // The ring of cells.
  f.panel(326, Y, 302, H); step(342, Y + 24, "One opening gives the bit");
  const cx = 480, cy = Y + 158, R1 = 92, R0 = 72, v = 0.135, r = 19.5 / K, a = v - hi / P + 1, b = v - lo / P + 1;
  const at = (q, RR) => [cx + RR * Math.sin(2 * Math.PI * q), cy - RR * Math.cos(2 * Math.PI * q)];
  const arc = (t0, t1, RR) => "A" + RR + " " + RR + " 0 " + (Math.abs(t1 - t0) > 0.5 ? 1 : 0) + " " + (t1 > t0 ? 1 : 0) + " " + at(t1, RR);
  const inside = (j) => [j, j + K].some((k) => k / K >= a && (k + 1) / K <= b), own = Math.floor(r * K);
  const cell = (j) => "M" + at(j / K, R1) + arc(j / K, (j + 1) / K, R1) + "L" + at((j + 1) / K, R0) + arc((j + 1) / K, j / K, R0) + "Z";
  for (let j = 0; j < K; j++) f.path(cell(j), { fill: inside(j) ? f.tone("public").fill : f.c.bg, stroke: inside(j) ? "public" : "ink3", sw: inside(j) ? 1.2 : 0.8 });
  f.path(cell(own), { stroke: "shared", sw: 2.4 });
  f.path("M" + at(a, R1 + 8) + arc(a, b, R1 + 8), { stroke: "public", sw: 3, cap: "butt" });
  for (const q of [a, b]) f.line(at(q, R0 - 4), at(q, R1 + 13), { stroke: "public", sw: 2 });
  const pv = at(v, (R0 + R1) / 2), pr = at(r, (R0 + R1) / 2);
  f.circle(pv[0], pv[1], 6, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" }); f.circle(pr[0], pr[1], 6, { fill: "shared", stroke: "bg", sw: 1.5, layer: "top" });
  f.text(at(v, R1 + 10)[0], at(v, R1 + 10)[1] - 2, "$v$, open", { tone: "public", weight: 600, size: SIZE.small });
  f.text(at(r, R1 + 16)[0], at(r, R1 + 16)[1], "$[r]$", { tone: "shared", weight: 600, anchor: "end" });
  const Ra = R0 - 13, en = v + 1 - 0.022;
  f.path("M" + at(r, Ra) + arc(r, en, Ra), { stroke: "shared", sw: 2 }); f.arrow(at(en - 0.004, Ra), at(v + 1, Ra), { tone: "shared", gap: 0, sw: 2 });
  f.text(cx, cy - 14, T`$\theta + E$`, { anchor: "middle", tone: "shared" });
  f.note(cx, cy + 22, "mod a prime", { anchor: "middle" });
  f.text(cx - 3, Y + 304, T`Open $v = \theta + E + r$. Then $[b] = 1$ if the cell of $r$ lies in the window laid back from $v$.`, { size: SIZE.small, anchor: "middle", width: 276 });
});
