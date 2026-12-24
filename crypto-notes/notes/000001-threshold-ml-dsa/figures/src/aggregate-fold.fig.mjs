import { figure, SIZE } from "./kit.mjs";

// Who can survive one fold, and for how many of the Q^2 challenge pairs.
export default figure({ alt: "Five samples sort the candidates before a fold. At most one pair of codewords matches four or more samples, and it survives for at most 2Q challenge pairs. Each other pair survives for one challenge pair, and spurious codewords for under 1.5Q." }, (f) => {
  const t = f.tone("stock"), x0 = 214, dx = 44, r = 11;
  const row = (y, hits) => hits.forEach((h, i) => {
    const x = x0 + i * dx;
    f.circle(x, y, r, { fill: h ? t.line : "bg", stroke: t.line, sw: 1.5 });
    if (!h) { f.line([x - 5, y - 5], [x + 5, y + 5], { stroke: t.line, sw: 1.5 }); f.line([x - 5, y + 5], [x + 5, y - 5], { stroke: t.line, sw: 1.5 }); }
  });
  f.note(24, 30, "candidate", { weight: 600 });
  f.note(x0 + 2 * dx, 30, "five samples", { anchor: "middle", weight: 600 });
  f.note(616, 30, "challenge pairs it survives", { anchor: "end", weight: 600 });
  f.panel(16, 50, 608, 56);
  f.text(28, 78, "**a matching pair**, at most one", { size: SIZE.small, width: 150 });
  row(78, [1, 1, 0, 1, 1]);
  f.text(608, 78, "$2Q$", { anchor: "end" });
  f.panel(16, 116, 608, 128);
  f.text(28, 180, "**other nearby pairs**, up to $L$", { size: SIZE.small, width: 150 });
  row(142, [1, 0, 0, 1, 1]); row(180, [0, 1, 0, 0, 1]); row(218, [0, 0, 1, 0, 0]);
  f.text(608, 180, "1 each", { anchor: "end" });
  f.panel(16, 254, 608, 64);
  f.text(28, 286, "**spurious**, folds of no pair", { size: SIZE.small, width: 150 });
  f.note(x0 + 2 * dx, 286, "must fit all five folded values", { anchor: "middle", size: SIZE.min });
  f.text(608, 286, "under $1.5Q$", { anchor: "end" });
  f.line([330, 334], [616, 334], { stroke: "ink", sw: 1.5 });
  f.text(608, 356, "$3.5Q + L$ of $Q^2$", { anchor: "end", weight: 600 });
  f.circle(36, 356, 8, { fill: t.line, stroke: t.line, sw: 1.5 }); f.note(52, 356, "matches");
  f.circle(146, 356, 8, { fill: "bg", stroke: t.line, sw: 1.5 }); f.line([142, 352], [150, 360], { stroke: t.line, sw: 1.4 }); f.line([142, 360], [150, 352], { stroke: t.line, sw: 1.4 }); f.note(162, 356, "misses");
});
