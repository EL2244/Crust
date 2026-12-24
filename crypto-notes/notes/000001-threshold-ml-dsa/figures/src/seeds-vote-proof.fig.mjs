import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Top: a label's digits and a party's published key give a ciphertext of its exact partial under the party's short key. Below: one response feeds a coarse check modulo the large modulus and a fine check modulo a small prime, and together they bound the noise over the integers." }, (f) => {
  const a = f.value(165, 46, T`digits of a label`, "public");
  const k = f.value(475, 46, T`party $i$'s published key`, "public");
  const ct = f.value(320, 136, T`exact partial, encrypted under $\mathbf{u}_i$`, "encrypted");
  f.arrow(a.bottom, [ct.l + 50, ct.t]); f.arrow(k.bottom, [ct.r - 50, ct.t]);
  const v = f.step(320, 246, T`vote: noisy partial, one response $\mathbf{z} = \mathbf{y} + c\mathbf{u}_i$`);
  f.arrow(ct.bottom, v.top, { label: "noisy decryption", side: "right" });
  const g1 = f.gate(165, 356, T`$\bar c \hat e$ short mod $\hat Q$`);
  const g2 = f.gate(475, 356, T`$2\hat e$ short mod $\hat q$`);
  f.arrow([v.l + 70, v.b], g1.top); f.arrow([v.r - 70, v.b], g2.top);
  const n1 = f.note(g1.cx, g1.b + 10, T`alone, a noise $v/257$ passes`, { anchor: "middle", v: "top" });
  const n2 = f.note(g2.cx, g2.b + 10, "by a projection", { anchor: "middle", v: "top" });
  const z = f.value(320, 486, T`$2\hat e$ short over $\mathbb{Z}$`, "public");
  f.arrow([g1.cx, n1.b + 6], [z.l + 40, z.t]); f.arrow([g2.cx, n2.b + 6], [z.r - 40, z.t]);
  f.note(z.r + 16, z.cy, "combining the checks", { v: "middle" });
});
