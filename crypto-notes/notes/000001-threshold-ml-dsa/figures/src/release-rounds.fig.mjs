import { figure, SIZE } from "./kit.mjs";
const T = String.raw;
const w_ = T`$\mathbf{w}$`, w1 = T`$\mathbf{w}_1$`, z_ = T`$\mathbf{z}$`;

export default figure({ alt: "The rounds of one attempt after the message, for thirteen forms of release. Yedoma, which runs the standard's tests in secret slots and withholds until two checks have passed, takes eight rounds among 3f + 1 parties and fifteen among 2f + 1. Withholding after checked openings takes six rounds, a check of MACs in the open five, proofs of the scores four (checked in the open in Glaze, and on shares under a lock in Pingo) or three if they travel beside the scores, a mask times a check value four or three, two layers of locks three or four (Serac, with the low part in one stage), labels under a layer of keys three (Frazil), and garbled tables two, with or without a coin that shifts an open commitment. A linear lock on the test of each coefficient would take two, but a lower bound makes it 82 MB long." }, (f) => {
  // The third column is a little wider than the others, for the word commit.
  const x0 = 194, gap = 4, ws = [49, 49, 60, 49, 49, 49, 49, 49], xs = ws.map((_, k) => x0 + ws.slice(0, k).reduce((a, w) => a + w + gap, 0)), h = 40, rowH = 56, y0 = 40;
  ws.forEach((w, k) => f.note(xs[k] + w / 2, 20, String(k + 1), { anchor: "middle", weight: 600 }));
  f.note(16, 20, "round after the message", { weight: 600 });
  const O = "stock", R = "public";
  const rows = [
    ["withhold after checks", "Yedoma, among $3f + 1$", [[w1, O], ["$v_j$", O], ["$b_j$", R], ["$v_j$", O], ["$b_j$,\ncheck", R], ["low", O], ["check", R], [z_, R]], null, "15 rounds among $2f + 1$; two more if hints are in doubt"],
    ["withhold", "Majority Moulin", [["agree", O], [w_, O], [w_, O], ["$v$", O], ["$b$", R], [z_, R]]],
    ["check in the open", "plain MACs", [[w_, O], ["$v$", O], ["commit", R], ["open", R], [z_, R]]],
    ["prove in the open", "Glaze", [[w_, O], ["$v$", O], ["prove", R], [z_, R]], "a proof of 55.6 kB"],
    ["prove beside the score", "Glaze, a form on samples", [[w_, O], ["$v$,\nprove", R], [z_, R]], ["coins checked ahead, and", "some attempts proved at once"]],
    ["prove on shares, lock", "Pingo", [[w_, O], ["$v$", O], ["prove", R], [z_, R]], ["a proof of 3 kB,", z_ + " under a key"]],
    ["open, then multiply", "the two covers", [[w_, O], ["$v$", O], [T`$\delta - \phi$`, R], [z_, R]], T`under $\mathbf{a}\delta$`],
    ["multiply at once", "local product, labels, lock", [[w_, O], ["$v$", O], [z_, R]], "under a mask or a key"],
    ["lock in two layers", "Serac, in one stage", [[w1, O], ["low, $v$", O], [z_, R]], ["under both layers of keys;", "4 rounds below $2f + 1$ signers"]],
    ["labels under keys", "Frazil", [["coin", O], ["$v$", O], [z_, R]], ["under the accept label;", "a true no opens the next attempt"]],
    ["garble the verdict", "Graupel in two rounds", [[w_, O], [T`$v$, $\mathbf{z}$`, R]], "all but one corrupt (a sketch)"],
    ["garble, after a coin", "Majority Moulin, Frazil", [["coin", O], [T`$v$, $\mathbf{z}$`, R]], ["Frazil sends 25 kB more per", "signature at 17 of 25"]],
    ["lock each coefficient", "only linear algebra", [[w1, O], [T`$\psi$, $\mathbf{m}$`, "barred"]], "82 MB or more in all"],
  ];
  const cell = (x, y, w, hh, kind) => { if (kind === "barred") { f.rect(x, y - hh / 2, w, hh, { fill: f.hatch(), r: 6, opacity: 0.35 }); f.rect(x, y - hh / 2, w, hh, { stroke: "ink", sw: 1.5, r: 6 }); }
    else f.rect(x, y - hh / 2, w, hh, { fill: f.tone(kind).fill, stroke: kind, sw: kind === O ? 1 : 2.25, r: hh > 20 ? 6 : 3 }); };
  let top = y0;
  rows.forEach(([a, b, cells, tail, under], i) => { const H = rowH + (under ? 22 : 0), y = top + rowH / 2, last = cells.length - 1;
    if (i % 2 === 0) f.panel(8, top, 624, H, { r: 6 });
    f.text(16, y - 10, a, { size: SIZE.small, weight: 600 }); f.note(16, y + 11, b, { size: SIZE.min });
    cells.forEach(([s, kind], k) => { cell(xs[k], y, ws[k], h, kind);
      s.split("\n").forEach((t, j, all) => f.text(xs[k] + ws[k] / 2, y - 1 + 17 * (j - (all.length - 1) / 2) + (all.length === 1), t, { size: SIZE.min, anchor: "middle", weight: 500, ...(kind === "barred" ? { halo: true } : { tone: kind }) })); });
    [].concat(tail ?? []).forEach((s, k, all) => f.note(xs[last] + ws[last] + 10, y + 20 * (k - (all.length - 1) / 2), s, { size: SIZE.min }));
    if (under) f.note(x0, y + h / 2 + 16, under, { size: SIZE.min });
    top += H; });
  const y = top + 22;
  [[16, O, "fixes the verdict"], [186, R, "obeys it"], [296, "barred", "long by a lower bound"]].forEach(([x, k, s]) => { cell(x, y, 18, 14, k); f.note(x + 26, y, s, { size: SIZE.min }); });
});
