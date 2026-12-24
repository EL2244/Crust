import { figure, OBSTACLE as O, SIZE } from "./kit.mjs";

// One signature's committed bits, read as bits by the Boolean half and as integers by the ring half.
export default figure({ alt: "One signature is committed once as bits. The Boolean half reads seven bits of each coefficient of w' and h and runs UseHint, SHAKE and SampleInBall. The ring half reads the bits of z, w', h and c as integers through a link in the exponent and checks the ring equation and the digest." }, (f) => {
  const s = 17, gap = 3, x0 = 128, t = f.tone("stock");
  const strip = (y, label, kinds) => {
    f.text(x0 - 14, y + s / 2, label, { anchor: "end" });
    kinds.forEach((k, i) => f.rect(x0 + i * (s + gap), y, s, s, { r: 3, fill: k === "both" ? t.line : "bg", stroke: t.line, sw: 1.3 }));
    return x0 + kinds.length * (s + gap) - gap;
  };
  const rep = (k, n) => Array(n).fill(k);
  f.panel(20, 20, 600, 200);
  f.head(36, 42, "committed once, as bits");
  strip(66, "$\\mathbf{z}$", rep("ring", 20));
  strip(94, "$\\mathbf{w}'$", [...rep("both", 6), ...rep("ring", 18)]);
  strip(122, "$\\mathbf{h}$", rep("both", 1));
  strip(150, "$c$", rep("both", 2));
  f.note(606, 131, "filled: both halves read it", { anchor: "end" });
  f.note(606, 158, "open: the ring half alone", { anchor: "end" });
  f.text(x0 - 14, 191, "Keccak", { anchor: "end", size: SIZE.small });
  f.rect(x0, 178, 24 * (s + gap) - gap, 26, { r: 3, fill: t.fill, stroke: t.line, sw: 1.3 });
  f.text(x0 + 238, 191, "6,000 of 8,064 words, Boolean half alone", { anchor: "middle", size: SIZE.min });

  const y = 330;
  f.panel(20, y, 262, 232);
  f.head(36, y + 24, "Boolean half");
  f.note(268, y + 24, "$\\mathrm{GF}(2)$", { anchor: "end" });
  const a = f.step(148, y + 68, "UseHint", { hard: O.rounding, w: 216 });
  const b = f.step(148, y + 130, "SHAKE, ten permutations", { hard: O.hash, w: 216, size: SIZE.small });
  const c = f.step(148, y + 194, "SampleInBall", { hard: true, w: 216 });
  f.arrow(a.bottom, b.top); f.arrow(b.bottom, c.top);

  f.panel(302, y, 318, 232);
  f.head(318, y + 24, "ring half");
  f.note(606, y + 24, "mod $q$ and mod $q'$", { anchor: "end" });
  f.step(461, y + 78, "$\\mathbf{A}\\mathbf{z} - c\\mathbf{t}_1 2^d = \\mathbf{w}'$", { tone: "stock", w: 270 });
  f.step(461, y + 140, "$\\sum_j \\mathbf{G}_j \\mathbf{X}_j \\approx \\mathsf{D}$", { tone: "stock", w: 270 });
  f.note(461, y + 198, "tested at one random point", { anchor: "middle" });

  f.arrow([148, 220], [148, y], { label: "as bits", sw: 2 });
  const g = f.gate(461, 262, "link: $g^{a} = \\prod_i (g^{2^i})^{a_i}$", { size: SIZE.label, h: 46 });
  f.arrow([461, 220], g.top, { sw: 2, head: false, gap: 0 }); f.arrow(g.bottom, [461, y], { sw: 2, label: "as integers" });
});
