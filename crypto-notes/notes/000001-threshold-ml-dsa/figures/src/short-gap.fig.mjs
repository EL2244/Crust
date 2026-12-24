import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The variance that fifty-five hint bits can bear, drawn as a bar. The low bits of the public key take two thirds of it. The signers share the rest, and beside corrupt signers only one slice hides the key: a ninth of the rest for nine signers, a seventeenth for seventeen." }, (f) => {
  const x = 86, w = 534, a = w * 0.663;
  f.brace([x, 44], [x + w, 44], T`variance of the gap $\mathbf{y}' + c\,\mathbf{s}_2 - c\,\mathbf{t}_0$ that 55 hint bits can bear`, { flip: true });
  [9, 17, 67].forEach((k, r) => { const y = 58 + r * 48, s = (w - a) / k, g = k > 40 ? 0.35 : 1;
    f.text(20, y + 18, T`$T = ` + k + "$", { size: 15, weight: 600 });
    f.rect(x, y, a - 2, 36, { fill: f.tone("stock").fill, stroke: "stock", r: 4, sw: 1.2 });
    if (r === 1) f.text(x + a / 2, y + 18, T`$c\,\mathbf{t}_0$: deviation 16,550`, { size: 15, anchor: "middle" });
    for (let i = 0; i < k; i++) f.rect(x + a + i * s + g, y, s - 2 * g, 36, { fill: i === k - 1 ? "secret" : f.tone("secret").fill, stroke: "secret", r: k > 40 ? 0 : 2, sw: k > 40 ? 0.4 : 1 }); });
  f.brace([x + a, 206], [x + w, 206], T`$T$ signers share 11,800`, { tone: "secret" });
  f.rect(x, 222, 14, 14, { fill: "secret", r: 2 }); f.note(x + 22, 229, "the slice of one honest signer");
});
