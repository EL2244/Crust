import { figure } from "./kit.mjs";
const T = String.raw, lg = Math.log2;

// The numbers are those of code/calc/published/room.py.
const raccoon = { signers: lg(1024) / 2, signatures: 64 / 2, noise: 42, modulus: 49 };
raccoon.key = raccoon.noise - raccoon.signers - raccoon.signatures;
const mldsa = { key: lg(7.2) + lg(49) / 2, noise: lg(117268), bound: lg(2 ** 19 - 196), modulus: lg(8380417) };
const proof = lg(727266);

export default figure({ alt: "Bits of noise on one logarithmic line. Threshold Raccoon spends 5 bits on the key term, 32 on signatures and 5 on signers, under a 49-bit modulus. ML-DSA-65 spends 6 bits on the key term and has 11 left, under its bound of 19 bits and its modulus of 23. Zhu and Tessaro's rule for two-round proofs asks for six times the noise that passes, for two signers and one signature." }, (f) => {
  const x0 = 30, w = 580, px = (v) => x0 + w * v / 51, h = 30;
  const bar = (a, b, y, tone, s) => { const t = f.tone(tone);
    f.rect(px(a), y - h / 2, px(b) - px(a), h, { fill: t.fill, stroke: t.line, sw: 1.3, r: 3 });
    if (s) f.text((px(a) + px(b)) / 2, y, s, { size: 15, tone, anchor: "middle" }); };
  const post = (v, y, s, o = {}) => { f.line([px(v), y - h / 2 - 8], [px(v), y + h / 2 + 8], { stroke: "ink", sw: 2.2, layer: "top" });
    f.text(px(v) + (o.dx ?? 0), y - h / 2 - 12, s, { size: 15, anchor: o.anchor ?? "middle", v: "bottom" }); };
  const axis = 392;
  for (let v = 0; v <= 50; v += 10) { f.line([px(v), axis - 5], [px(v), axis + 5], { stroke: "ink2", sw: 1.2 });
    f.text(px(v), axis + 10, "$2^{" + v + "}$", { size: 15, color: "ink2", anchor: "middle", v: "top" }); }
  f.line([px(0), axis], [px(51), axis], { stroke: "ink2" });

  const y1 = 72; f.text(x0, 30, "**Threshold Raccoon**, 192 bits");
  bar(0, raccoon.key, y1, "secret", T`$c\mathbf{s}$`);
  bar(raccoon.key, raccoon.key + raccoon.signatures, y1, "budget", T`$\sqrt{Q_s}$ for $2^{64}$ signatures`);
  bar(raccoon.noise - raccoon.signers, raccoon.noise, y1, "shared", T`$\sqrt{T}$`);
  post(raccoon.modulus, y1, "$q$");
  f.brace([px(raccoon.key), y1 + h / 2 + 2], [px(raccoon.noise), y1], "37 bits");

  const y2 = 208; f.text(x0, 166, "**ML-DSA-65**");
  bar(0, mldsa.key, y2, "secret", T`$c\mathbf{s}$`);
  bar(mldsa.key, mldsa.noise, y2, "budget", T`$\sqrt{Q_s T}$`);
  post(mldsa.bound, y2, T`bound on $\mathbf{z}$`, { anchor: "end", dx: 14 });
  post(mldsa.modulus, y2, "$q$");
  f.brace([px(mldsa.key), y2 + h / 2 + 2], [px(mldsa.noise), y2], "11 bits");

  const y3 = 346; f.text(x0, 304, "**Zhu and Tessaro**");
  bar(0, proof, y3, "plain");
  bar(mldsa.noise, proof, y3, "stock");
  f.line([px(mldsa.noise), y2 + h / 2], [px(mldsa.noise), y3 + h / 2 + 8], { stroke: "ink", sw: 1.3, dash: "4 4", layer: "top" });
  f.note(px(mldsa.noise) + 8, 280, "widest noise that passes");
  f.text(px(proof) + 10, y3, "six times too wide,\nfor two signers and one signature", { size: 15 });
});
