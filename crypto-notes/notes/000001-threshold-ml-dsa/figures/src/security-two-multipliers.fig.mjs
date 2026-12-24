import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Three rows with one shape: a mask serves two openings in which a secret meets two known multipliers, and the difference of the openings shows the secret. The rows are a nonce under two challenges, the mask of the scalar test under two challenges, and a share of the nonce under the challenge that was due and the one that a faulty party used." }, (f) => {
  const X0 = 84, X1 = 272, X2 = 528, h = 128, y0 = 46;
  f.note(X0, 26, "used twice", { anchor: "middle", weight: 600 });
  f.note(X1, 26, "two openings", { anchor: "middle", weight: 600 });
  f.note(X2, 26, "their difference", { anchor: "middle", weight: 600 });
  const rows = [
    ["a clone, or a repeated source", T`$\mathbf{y}$`, "secret", T`$\mathbf{y} + c\,\mathbf{s}_1$`, T`$\mathbf{y} + c'\mathbf{s}_1$`, T`$(c - c')\,\mathbf{s}_1$`, "nonce"],
    ["a clone, with no attempt passing", T`$E + r$`, "shared", T`$E + r + \theta(c)$`, T`$E + r + \theta(c')$`, T`$\theta(c) - \theta(c')$`, "mask of the test"],
    [T`a fault or another build, beside $f$ cheaters`, T`$\mathbf{y}^{(i)}$`, "secret", T`due: $\mathbf{y}^{(i)} + c\,\mathbf{s}_1^{(i)}$`, T`sent: $\mathbf{y}^{(i)} + c'\mathbf{s}_1^{(i)}$`, T`$(c - c')\,\mathbf{s}_1^{(i)}$`, "nonce share"],
  ];
  rows.forEach(([why, m, role, a, b, d, name], i) => {
    const y = y0 + i * (h + 12), cy = y + h / 2 + 10;
    f.panel(20, y, 600, h);
    f.note(34, y + 18, why, { weight: 600 });
    const M = f.value(X0, cy, m, role); f.note(X0, M.b + 16, name, { anchor: "middle" });
    const A = f.value(X1, cy - 23, a, "public", { w: 190 }), B = f.value(X1, cy + 25, b, "public", { w: 190 });
    f.arrow(M.right, A.left); f.arrow(M.right, B.left);
    const minus = f.circle(404, cy, 13, { fill: "bg", stroke: "ink2" }); f.text(404, cy, T`$-$`, { anchor: "middle" });
    f.arrow(A.right, minus.at(0.12, 0.2), { head: false }); f.arrow(B.right, minus.at(0.12, 0.8), { head: false });
    const D = f.value(X2, cy, d, "secret", { w: 156, sw: 2.4 });
    f.arrow(minus.right, D.left);
  });
});
