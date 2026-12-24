import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// Lengths are to scale. Names are whole ML-DSA-65 keys, and the KEM is the composite of ML-KEM-1024 and P-521.
export default figure({ alt: "The three messages of the hybrid handshake with their parts drawn to scale." }, (f) => {
  const A = 64, B = 576, k = 430 / 5042, h = 30, ys = [104, 204, 304];
  f.party(A, 34, "D"); f.party(B, 34, "L"); f.text(A + 26, 34, "dialer", { size: SIZE.small, weight: 500 }); f.text(B - 26, 34, "listener", { size: SIZE.small, weight: 500, anchor: "end" });
  for (const x of [A, B]) f.line([x, 52], [x, 352], { stroke: "rule", sw: 2, layer: "back" });
  const style = { name: [f.tone("stock").fill, "stock", "ink"], ek: [f.tone("public").fill, "public", "ink"], ct: [f.tone("encrypted").fill, "encrypted", "ink"], sig: ["stock", "stock", f.tone("stock").on], tag: ["ink", "ink"] };
  const msg = (y, right, parts) => { const total = parts.reduce((a, p) => a + p[1], 0); let x = (A + B) / 2 - total * k / 2;
    for (const [kind, n, s] of parts) { const w = n * k, [fill, stroke, color] = style[kind];
      f.rect(x + 1, y - h, Math.max(w - 2, 2), h, { fill, stroke, sw: 1.1, r: kind === "tag" ? 0.5 : 3 });
      if (s) f.text(x + w / 2, y - h / 2, s, { size: SIZE.small, weight: kind === "sig" ? 600 : 400, anchor: "middle", color }); x += w; }
    f.arrow(right ? [A, y + 12] : [B, y + 12], right ? [B, y + 12] : [A, y + 12], { sw: 1.8, gap: 3 });
    f.note((A + B) / 2, y + 28, total.toLocaleString("en-US") + " B", { anchor: "middle", size: SIZE.min }); };
  msg(ys[0], true, [["name", 1952, "name $D$"], ["ek", 1701, T`fresh $\mathsf{ek}$`]]);
  msg(ys[1], false, [["ct", 1701, T`$\mathsf{ct}$`], ["sig", 3309, "signature of $L$"], ["tag", 32]]);
  msg(ys[2], true, [["sig", 3309, "signature of $D$"], ["tag", 32]]);
  const v = f.step((A + B) / 2, 380, T`both sign $L \parallel D \parallel \mathsf{ek} \parallel \mathsf{ct}$`, { tone: "stock", size: SIZE.small });
  const y = v.b + 30;
  f.rect(24, y - 9, 304 * k, 18, { stroke: "ink2", sw: 1.3, dash: "3 2", r: 2 }); f.note(24 + 304 * k + 10, y, "the classical handshake, whole: 304 B");
  f.rect(430, y - 9, 3, 18, { fill: "ink", r: 0.5 }); f.note(441, y, "key confirmation, 32 B");
});
