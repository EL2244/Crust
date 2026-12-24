import { figure } from "./kit.mjs";

// Rungs 1 and 2 in detail: which game each design's core ends in, and what joins the games.
export default figure({ alt: "The games of rung 1 and the instances of rung 2, with the designs whose proofs end at each. Yedoma ends beside Gyre, at the stock signer with the low bits of the key given. Serac ends at key-only forgery beside Moulin and Graupel, and so do Frazil and Nunatak on cores, which also needs rung 2 for its masks. Ogive ends on rung 2, and so does Pingo in its form on stock pieces." }, (f) => {
  const W = 262, cx = 151, dx = 316, ys = [74, 200, 356, 552];
  f.panel(8, 10, 624, 432); f.panel(8, 478, 624, 138);
  f.note(620, 28, "rung 1", { anchor: "end", weight: 600 }); f.note(620, 495, "rung 2", { anchor: "end", weight: 600 });
  const game = (k, head, sub) => { const b = f.step(cx, ys[k], "", { w: W, h: 62, tone: k < 3 ? "stock" : undefined });
    f.text(cx, ys[k] - 12, head, { anchor: "middle", weight: 600 }); f.note(cx, ys[k] + 13, sub, { anchor: "middle" }); return b; };
  const g = [
    game(0, "ML-DSA is unforgeable", "key $(\\rho, \\mathbf{t}_1)$, signing oracle"),
    game(1, "the same, low bits given", "key $(\\rho, \\mathbf{t})$, signing oracle"),
    game(2, "key-only forgery is hard", "key $(\\rho, \\mathbf{t})$, no oracle"),
    game(3, "MLWE and SelfTargetMSIS", "ML-DSA-65's own instances"),
  ];
  f.arrow(g[0].bottom, g[1].top, { label: "learn $\\mathbf{t}_0$ from signatures", side: "right" });
  f.arrow(g[1].bottom, g[2].top, { label: "ask for nothing", side: "right" });
  f.arrow(g[3].top, g[2].bottom, {});
  f.note(cx + 8, 460, "swap the key, extract");
  // Rows of chips beside one game. A later row holds forms that need a word, which stands beside their chips.
  const dots = { stroke: "ink3", sw: 1.2, dash: "2 4" };
  const hang = (k, rows, note) => { const mid = ys[k] - (rows.length > 1 ? 10 : 12), y = rows.map((_, i) => mid + 36 * (i - (rows.length - 1) / 2)), fork = dx - 2; let b;
    rows.forEach(([chips, word], i) => { b = f.chips(dx + 20, y[i], 292, chips, { v: "middle" });
      if (word) f.note(dx + 20 + chips.reduce((a, c) => a + f.chipWidth(c[0], c[1]) + 7, 1), y[i], word); });
    f.note(dx + 20, b.b + 6, note, { v: "top", width: 285 });
    f.line([g[k].r + 4, mid], [rows.length % 2 ? dx + 14 : fork, mid], dots);
    if (rows.length > 1) f.poly([[dx + 14, y[0]], [fork, y[0]], [fork, y.at(-1)], [dx + 14, y.at(-1)]], { ...dots, open: true }); };
  hang(0, [[[["lists", "list"], ["aggregates", "aggregate", { soft: true }]]]], "pass the forgery on");
  // Yedoma runs the standard's tests in secret on seeds, and asks the standard signer with t given.
  hang(1, [[[["Gyre", "gyre"], ["all tests in secret", "moulin", { soft: true }]]], [[["Yedoma", "moulin"]], "these tests, on seeds"]], "ask the signer, leave $H$ alone");
  // Nunatak on cores ends there and needs ML-DSA-65's MLWE for its masks.
  hang(2, [[[["Moulin", "moulin"], ["Serac", "moulin"], ["Graupel", "graupel"]]], [[["Frazil", "moulin"]]], [[["Nunatak on cores", "gyre", { soft: true }]], "masks: rung 2"]], "standard key, simulate by setting $H$");
  // Pingo reaches rung 2 in its form on stock pieces.
  hang(3, [[[["Rime", "rime"], ["Ogive", "joint"], ["Nilas", "short"]]], [[["Pingo", "joint", { soft: true }]], "on stock pieces"]], "the key is a sum of pieces");
});
