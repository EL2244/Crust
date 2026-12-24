import { figure } from "./kit.mjs";

export default figure({ alt: "A coalition finds a request and a target with the same challenge at one known commitment, and moves the signature. Below, the cost of this search beside the level of each scheme." }, (f) => {
  // The two lists, with one match.
  const X = 20, W = 600, y0 = 16, rows = 5, dy = 34, top = y0 + 62, lx = X + 96, rx = X + W - 96;
  f.panel(X, y0, W, 300);
  f.text(lx, y0 + 24, "requests", { weight: 600, anchor: "middle" }); f.text(rx, y0 + 24, "targets", { weight: 600, anchor: "middle" });
  f.note(X + W / 2, y0 + 24, "challenges at one known $\\mathbf{w}_1$", { anchor: "middle" });
  const L = [3, 0, 5, 2, 7], R = [6, 1, 4, 8, 5];
  const bar = (cx, cy, k, hit) => { for (let b = 0; b < 6; b++) { const on = ((k * 37 + 28) >> b) & 1;
    f.rect(cx - 39 + 13 * b, cy - 7, 11, 14, { r: 2, fill: on ? (hit ? "public" : "ink3") : "none", stroke: hit ? "public" : "ink3", sw: 1 }); } };
  for (let i = 0; i < rows; i++) { const y = top + i * dy;
    f.text(lx - 44, y, "$\\mu_" + (i + 1) + "$", { size: 15, anchor: "middle" }); bar(lx + 24, y, L[i], L[i] === 5);
    f.text(rx + 46, y, "$\\mu^\\ast_" + (i + 1) + "$", { size: 15, anchor: "middle" }); bar(rx - 22, y, R[i], R[i] === 5); }
  f.arrow([lx + 70, top + 2 * dy], [rx - 68, top + 4 * dy], { tone: "public", sw: 2.2, both: true });
  f.text(X + W / 2 + 6, top + 2 * dy + 2, "same $c$", { size: 15, weight: 600, tone: "public", anchor: "middle" });
  const sy = y0 + 264, a = f.value(lx + 26, sy, "$(\\tilde{c}, \\mathbf{z}, \\mathbf{h})$ on $\\mu_3$", "public", { size: 15 }), b = f.value(rx - 26, sy, "$(\\tilde{c}^\\ast, \\mathbf{z}, \\mathbf{h})$ on $\\mu^\\ast_5$", "public", { size: 15 });
  f.arrow(a.right, b.left, { label: "swap the hash", sw: 2 });

  // The cost beside the level.
  const bx = X + 128, bw = W - 148, px = (v) => bx + bw * v / 270, by = y0 + 350, h = 40;
  const data = [["Schnorr", 130, 128], ["ML-DSA-44", 98.4, 128], ["ML-DSA-65", 114.7, 192], ["ML-DSA-87", 130.5, 256]];
  for (const t of [0, 64, 128, 192, 256]) { f.line([px(t), by - 18], [px(t), by + 4 * h - 16], { stroke: "rule", sw: 1, layer: "back" }); f.text(px(t), by + 4 * h - 10, String(t), { size: 14, color: "ink2", anchor: "middle", v: "top" }); }
  data.forEach(([name, cost, level], i) => { const y = by + i * h;
    f.text(bx - 10, y, name, { size: 15, anchor: "end", weight: i === 2 ? 600 : 400 });
    if (cost < level) { f.rect(px(cost), y - 9, px(level) - px(cost), 18, { fill: f.hatch(), r: 0, opacity: 0.6 }); }
    f.rect(px(0), y - 9, px(cost) - px(0), 18, { fill: "stock", r: 2 });
    f.text(px(cost) - 8, y, String(Math.round(cost)), { size: 14, weight: 600, anchor: "end", color: "bg" });
    f.line([px(level), y - 14], [px(level), y + 14], { stroke: "ink", sw: 3, layer: "top" }); });
  f.text(bx + bw / 2, by + 4 * h + 16, "$\\log_2$ of hash calls: the search (bar) and the level (tick)", { size: 15, weight: 500, anchor: "middle", v: "top" });
});
