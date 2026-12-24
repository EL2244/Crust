import { figure } from "./kit.mjs";

// Five signers, two corrupt. A false polynomial of degree 2 fits two honest points at most. The disputed point is halved down to one seed.
export default figure({ alt: "Above, a corrupt prover publishes a polynomial of degree two through zero. It fits the true points of two honest signers and misses the third, who objects. Below, the disputed point is a sum over seeds that both hold. The two cut the sum into parts, follow a part on which they differ, and open one seed against their common root." }, (f) => {
  const X = (x) => 96 + 96 * x, Y = (v) => 196 - v, T = (x) => -24 + 20 * x - 3 * x * x, P = (x) => T(x) + 12 * (x - 1) * (x - 2);
  const curve = (g) => Array.from({ length: 51 }, (_, i) => [X(i / 10), Y(g(i / 10))]);
  f.line([X(0) - 30, Y(0)], [X(5) + 26, Y(0)], { stroke: "ink3", sw: 1, dash: "2 4" });
  f.line([X(0), 30], [X(0), Y(-40)], { stroke: "ink3", sw: 1 });
  f.poly(curve(T), { open: true, stroke: "shared", sw: 2.4 });
  f.poly(curve(P), { open: true, stroke: "public", sw: 2.4, dash: "6 5" });
  f.circle(X(0), Y(0), 5, { fill: "bg", stroke: "public", sw: 2, layer: "top" });
  f.circle(X(0), Y(T(0)), 5, { fill: "shared", layer: "top" });
  f.text(X(0) - 12, Y(0) - 12, "0", { anchor: "end", tone: "public", size: 15, weight: 600 });
  f.text(X(0) - 12, Y(T(0)) + 2, "$\\Delta \\ne 0$", { anchor: "end", tone: "shared", size: 15 });
  for (const x of [1, 2, 5]) f.circle(X(x), Y(T(x)), 5.5, { fill: "shared", layer: "top" });
  f.arrow([X(5), Y(T(5))], [X(5), Y(P(5))], { color: "ink", both: true, gap: 8 });
  f.text(X(5) - 10, Y(52), "no fit", { anchor: "end", size: 15, weight: 600 });
  f.text(X(3.9), Y(104), "published polynomial", { anchor: "end", tone: "public", size: 15, weight: 600 });
  f.text(X(3.3), Y(-16), "true points, from seeds", { anchor: "middle", tone: "shared", size: 15, weight: 600 });
  const names = { 1: "fits", 2: "fits", 3: "prover", 4: "", 5: "objects" };
  for (const x of [1, 2, 3, 4, 5]) f.party(X(x), 262, String(x), { corrupt: x === 3 || x === 4, r: 16, label: names[x] });

  const bar = (y, x0, w, k, hit) => { const c = w / k;
    for (let i = 0; i < k; i++) f.rect(x0 + i * c + 2, y, c - 4, 28, i === hit ? { fill: f.tone("secret").fill, stroke: "secret", sw: 2, r: 4 } : { fill: "panel", stroke: "ink3", sw: 1, r: 4 });
    for (let i = 0; i < k; i++) f.text(x0 + (i + 0.5) * c, y + 14, i === hit ? "$\\ne$" : "$=$", { anchor: "middle", size: 15, color: i === hit ? "ink" : "ink2" });
    return [x0 + hit * c + 2, x0 + (hit + 1) * c - 2]; };
  f.line([20, 326], [620, 326], { stroke: "ink3", sw: 1 });
  f.text(20, 348, "The point of 5 is a sum over seeds that 3 and 5 both hold.", { size: 15 });
  const a = bar(368, 150, 470, 6, 3), b = bar(436, 150, 470, 6, 1);
  f.note(20, 382, "sums of parts"); f.note(20, 450, "single terms");
  f.line([a[0], 396], [152, 436], { stroke: "secret", sw: 1.2, dash: "3 3" }); f.line([a[1], 396], [618, 436], { stroke: "secret", sw: 1.2, dash: "3 3" });
  const s = f.value((b[0] + b[1]) / 2, 520, "seed and path", "secret"), g = f.gate(500, 520, "fits the pair root?");
  f.arrow([(b[0] + b[1]) / 2, 464], s.top, { tone: "secret" }); f.arrow(s.right, g.left);
  f.note(20, 520, "5 opens");
  f.note(g.cx, 556, "the term shows who lied", { anchor: "middle" });
});
