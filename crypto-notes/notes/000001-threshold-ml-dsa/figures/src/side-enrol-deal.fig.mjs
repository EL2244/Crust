import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One deal to seven new parties at threshold five. The dealer's polynomial passes through its own share and four pads. Offsets lead from two other pads to the curve, and one point is public because its pad was false." }, (f) => {
  const X = (i) => 60 + 74 * i, P = (x) => { const t = (x - 3.4) / 3.62; return 8 * t ** 4 - 8 * t ** 2 + 1 + 0.35 * t; };
  const Y = (v) => 128 - 52 * v, base = 296;
  f.line([X(0) - 20, base], [X(7) + 30, base], { stroke: "ink3" });
  f.poly(Array.from({ length: 141 }, (_, k) => [X(k / 20), Y(P(k / 20))]), { open: true, stroke: "shared", sw: 2.6 });
  for (let i = 0; i <= 7; i++) { f.line([X(i), base - 4], [X(i), base + 4], { stroke: "ink3" }); if (i) f.party(X(i), base + 26, String(i), { r: 14, idle: i !== 7, corrupt: i === 7 }); }
  f.text(X(0), base + 26, "0", { anchor: "middle" });
  for (const i of [0, 1, 2, 3, 4]) f.sign(X(i), Y(P(i)), "secret", 7);
  f.text(X(0) - 20, Y(P(0)) - 26, T`dealer's share $s_j$`, { weight: 600, tone: "secret" });
  f.text(X(3) + 10, Y(P(3)) - 30, T`$h_j$`, { tone: "shared", weight: 600 });
  for (const [i, own] of [[5, 60], [6, 266]]) {
    const y = Y(P(i)), s = own > y ? 1 : -1;
    f.sign(X(i), own, "secret", 7); f.circle(X(i), y, 5, { fill: "bg", stroke: "shared", sw: 2, layer: "top" });
    f.arrow([X(i), own - s * 7], [X(i), y + s * 5], { tone: "public", label: "offset", side: "right", labelTone: "public" });
  }
  f.sign(X(7), Y(P(7)), "public", 7);
  f.arrow([X(7), base - 6], [X(7), Y(P(7)) + 7], { tone: "public", label: "in clear", side: "left", labelTone: "public" });
  f.brace([X(1) - 14, base + 48], [X(4) + 14, base + 48], T`$T' - 1$ pads are the points`);
  f.brace([X(5) - 14, base + 48], [X(6) + 14, base + 48], "pad plus offset");
  f.note(X(7), base + 48, "false pad", { anchor: "middle", v: "top" });
});
