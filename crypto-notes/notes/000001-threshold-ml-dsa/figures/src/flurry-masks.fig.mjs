import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Five signers at threshold three send masked responses that look uniform modulo q. The masks cancel in the sum, which is short. The two corrupt signers remove their own nonces, and the key's shift is left under the sum of the three honest nonces." }, (f) => {
  const base = 210, top = 50, x0 = 50, dx = 54, h = [0.83, 0.31, 0.64, 0.95, 0.47], bad = [true, true, false, false, false];
  f.text(20, 20, T`responses $\mathbf{y}^{(i)} + cL_i[\mathbf{s}_1]_i + \text{masks}$, modulo $q$`, { size: 15, weight: 500 });
  const bar = (x, v, role) => { f.rect(x - 14, top, 28, base - top, { fill: "panel", r: 4, layer: "back" });
    f.rect(x - 14, base - v, 28, v, { fill: f.tone(role).fill, stroke: role, sw: 1.4, r: 4 }); };
  h.forEach((v, i) => { const x = x0 + i * dx; bar(x, v * (base - top), "shared"); f.party(x, base + 26, String(i + 1), { corrupt: bad[i], r: 15 }); });
  const a = 372, b = 520;
  f.arrow([x0 + 4 * dx + 22, 170], [a - 22, 170], { label: "sum", sw: 2 });
  bar(a, 38, "public"); f.text(a, base + 26, T`$\mathbf{z}$`, { anchor: "middle" });
  f.arrow([a + 22, 170], [b - 22, 170], { label: "less nonces 1 and 2", sw: 2, width: 96 });
  bar(b, 28, "budget");
  f.text(b, base + 14, T`$c\,\mathbf{s}_1$ under $h' = 3$ honest nonces`, { size: 15, width: 170, anchor: "middle", v: "top" });
  f.brace([x0 + 2 * dx - 17, base + 48], [x0 + 4 * dx + 17, base + 48], T`noise $\sigma_y\sqrt{h'}$`, { tone: "budget" });
});
