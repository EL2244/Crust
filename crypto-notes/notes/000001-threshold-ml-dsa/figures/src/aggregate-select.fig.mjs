import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Three one-digit signatures are multiplied by three public pairs and summed to a digest. To the holder of a trapdoor the pairs encrypt the bits 0, 1, 0, so the digest decrypts to the second signature." }, (f) => {
  const X = [250, 390, 530], y = [44, 112, 196, 258];
  f.panel(14, y[2] - 32, 612, 126);
  X.forEach((x, j) => f.party(x, y[0], String(j + 1)));
  f.note(26, y[0], "signer", { weight: 600 });
  f.note(26, y[1], "signature $x_j$", { weight: 600 });
  f.note(26, y[2], "pair $(g_j, g'_j)$,\nas all see it", { weight: 600 });
  f.note(26, y[3], "the same pair,\nto the trapdoor", { weight: 600 });
  [3, 8, 9].forEach((v, j) => f.value(X[j], y[1], "$" + v + "$", "stock", { w: 60, sw: j === 1 ? 2.4 : 1.3 }));
  ["412, 885", "835, 944", "209, 464"].forEach((s, j) => f.value(X[j], y[2], "$(" + s + ")$", "public", { w: 124 }));
  [0, 1, 0].forEach((b, j) => f.value(X[j], y[3], "$\\mathsf{Enc}(" + b + ")$", "encrypted", { w: 124, sw: j === 1 ? 2.4 : 1.3 }));
  X.forEach((x) => f.text(x, (y[1] + y[2]) / 2 - 8, "$\\times$", { anchor: "middle", color: "ink2" }));
  f.brace([X[0] - 62, y[3] + 38], [X[2] + 62, y[3] + 38], "");
  const d = f.value(X[1], 340, "$(\\mathsf{D}, \\mathsf{D}') = (797, 383)$", "public");
  f.note(26, d.cy, "digest: the sum", { weight: 600 });
  const k = f.value(226, 416, "$K = 7$", "secret");
  const p = f.step(X[1], 416, "$\\mathsf{D}' - K\\mathsf{D} = 804$");
  const o = f.value(578, 416, "$8$", "stock", { w: 56, sw: 2.4 });
  f.note(26, p.cy, "decoding", { weight: 600 });
  f.arrow(d.bottom, p.top); f.arrow(k.right, p.left); f.arrow(p.right, o.left, { label: "$\\div 100$" });
  f.note(k.cx, k.b + 8, "trapdoor", { anchor: "middle", v: "top" });
  f.note(p.cx, p.b + 8, "$100 \\cdot 8$ plus noise $4$", { anchor: "middle", v: "top" });
});
