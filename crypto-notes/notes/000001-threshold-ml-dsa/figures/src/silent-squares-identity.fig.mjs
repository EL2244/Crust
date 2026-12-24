import { figure } from "./kit.mjs";
export default figure({ alt: "Sparse noise expands to a polynomial whose values are the generator's outputs. Pairwise seeds give shares of its unreduced square. The opened squares are true when the square equals the quotient times the modulus plus their interpolant, so parties commit to the quotient, toss a point and test the identity there, where tags on the noise cover the value." }, (f) => {
  const e = f.value(104, 40, "sparse noise $e_k$", "secret"), a = f.value(320, 40, "$[\\tilde{a}(Y)]$", "shared"), l = f.value(545, 40, "outputs $[a]$", "shared");
  f.arrow(e.right, a.left, { label: "public $c_k$" }); f.arrow(a.right, l.left, { label: "roots of $\\Phi$" });
  const s = f.value(320, 130, "$[\\tilde{a}(Y)^2]$, unreduced", "shared"), o = f.value(545, 130, "opened $a^2$", "public");
  f.arrow(e.bottom, s.left, { via: [[104, 130]] }); f.text(166, 116, "pair seeds", { size: 14, anchor: "middle" }); f.arrow(s.right, o.left);
  const q = f.step(320, 215, "commit to the quotient $Q$", { tone: "stock" }), r = f.value(545, 215, "interpolant $R$", "public");
  f.arrow(s.bottom, q.top, { label: "divide by $\\Phi$" }); f.arrow(o.bottom, r.top);
  const t = f.value(98, 300, "tags on noise", "shared"), g = f.gate(400, 300, "$\\tilde{a}(r)^2 = Q(r)\\Phi(r) + R(r)$ ?");
  f.arrow(q.bottom, [320, g.t]); f.arrow([590, r.b + 2], g.right, { via: [[590, 300]] }); f.arrow(t.right, g.left, { label: "$\\tilde{a}(r)$" });
  f.note(400, g.b + 18, "at a point $r$ tossed after the commitment", { anchor: "middle" });
});
