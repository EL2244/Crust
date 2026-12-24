import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The pads of five base parties define a polynomial; a sixth party has an offset, and a late seventh party has helpers." }, (f) => {
  const X = (i) => 56 + 74 * i, P = (x) => { const t = (x - 3.4) / 3.62; return 8 * t ** 4 - 8 * t ** 2 + 1 + 0.35 * t; };
  const Y = (v) => 128 - 52 * v, base = 296;
  f.line([X(0) - 20, base], [X(7) + 36, base], { stroke: "ink3" });
  f.poly(Array.from({ length: 141 }, (_, k) => [X(k / 20), Y(P(k / 20))]), { open: true, stroke: "seed", sw: 2.6 });
  for (let i = 0; i <= 7; i++) { f.line([X(i), base - 4], [X(i), base + 4], { stroke: "ink3" }); if (i) f.party(X(i), base + 26, String(i), { r: 14, idle: i === 7 }); }
  f.text(X(0), base + 26, "0", { anchor: "middle" });
  for (const i of [1, 2, 3, 4, 5]) f.sign(X(i), Y(P(i)), "secret", 7);
  f.marker(X(0), Y(P(0)), "seed", { r: 10 });
  f.text(X(0) - 14, Y(P(0)) - 34, T`seed $= H(P_u(0))$`, { weight: 600, tone: "seed" });
  const own = 262; f.sign(X(6), own, "secret", 7); f.circle(X(6), Y(P(6)), 5, { fill: "bg", stroke: "seed", sw: 2, layer: "top" });
  f.arrow([X(6), own - 7], [X(6), Y(P(6)) + 5], { tone: "public", label: T`offset $o$`, side: "left", labelTone: "public" });
  f.circle(X(7), Y(P(7)), 5, { fill: "bg", stroke: "seed", sw: 2, layer: "top" });
  for (const d of [-1, 0, 1]) { f.sign(X(7) + 24 * d, own, "encrypted", 7); f.arrow([X(7) + 24 * d, own - 9], [X(7) + 5 * d, Y(P(7)) + 8], { tone: "encrypted", dash: true, sw: 1.2 }); }
  f.brace([X(1) - 14, base + 48], [X(5) + 14, base + 48], T`base: $T$ pads $x^{(i)}$ are the points`);
  f.note(X(6) - 4, base + 48, "own pad", { anchor: "middle", v: "top" }); f.note(X(7) + 6, base + 48, T`late: $f+1$
of $2f+1$
helpers`, { anchor: "middle", v: "top" });
});
