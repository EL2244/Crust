import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "The chain finalizes blocks by lists. Five lanes below sign each block, one block in k, the last block of each epoch, or a range of blocks under a short-lived key that a long-term key certifies or that validators vouch for." }, (f) => {
  const n = 16, x0 = 196, dx = 27, X = (i) => x0 + i * dx, yc = 58, lag = 7, y0 = 122, dy = 62, last = (i) => i % 8 === 7;
  f.panel(20, 14, 600, 76);
  f.text(34, 44, "consensus", { weight: 600 }); f.note(34, 66, "lists finalize", { size: SIZE.min });
  for (let i = 0; i < n; i++) { f.rect(X(i) - 7, yc - (last(i) ? 19 : 13), 14, last(i) ? 38 : 26, { fill: last(i) ? "ink" : f.tone("stock").fill, stroke: last(i) ? "ink" : "ink3", sw: 1, r: 2 });
    f.line([X(i), yc + 20], [X(i), y0 + 4 * dy + 26], { stroke: last(i) ? "ink3" : "rule", sw: 1, layer: "back" }); }
  f.note(X(7), 26, "last block", { size: SIZE.min, anchor: "middle" });
  const rows = [["each block", "Tracked Moulin"], ["one block in $k$", "Gyre"], ["last blocks", "Gyre, majority Moulin"], ["certified range", "range keys, Nilas"], ["vouched range", "range keys, Nilas"]];
  rows.forEach(([h, s], r) => { const y = y0 + r * dy; f.text(34, y - 9, h, { size: SIZE.small, weight: 600 }); f.note(34, y + 11, s, { size: SIZE.min });
    if (r) f.line([20, y - dy / 2], [620, y - dy / 2], { stroke: "rule", sw: 1, layer: "back" }); });
  const Y = (r) => y0 + r * dy, sig = (i, y, fam) => f.marker(X(i) + lag, y, fam, { r: 6.5, edge: "bg" });
  const back = (i, j, y) => f.arrow([X(i) - 3, y], [X(j) - 3, y], { tone: "public", sw: 1.4, dash: "2 3", gap: 0 });
  for (let i = 0; i < n; i++) sig(i, Y(0), "gyre");
  for (const i of [3, 7, 11, 15]) { sig(i, Y(1), "gyre"); back(i, i - 3, Y(1)); }
  for (const i of [7, 15]) { sig(i, Y(2), "gyre"); back(i, i - 7, Y(2)); }
  for (const r of [3, 4]) for (const [a, b] of [[0, 3], [4, 7], [8, 11], [12, 15]]) { const y = Y(r);
    f.rect(X(a) - 4, y + 1, X(b) - X(a) + 22, 22, { fill: f.tone("budget").fill, stroke: "budget", sw: 1, r: 11 });
    for (let i = a; i <= b; i++) f.marker(X(i) + lag, y + 12, "short", { r: 5.5 });
    f.marker(X(a) + lag, y - 15, r === 3 ? "gyre" : "list", { r: r === 3 ? 7.5 : 7 }); f.line([X(a) + lag, y - 7], [X(a) + lag, y + 1], { stroke: r === 3 ? "public" : "stock", sw: 1.6 }); }
  const l = f.legend(22, Y(4) + 44, 600, [["gyre", "long-term key signs"], ["short", "short-lived key signs"], ["list", "validators vouch"]]);
  f.arrow([60, l.b + 14], [24, l.b + 14], { tone: "public", sw: 1.4, dash: "2 3", gap: 0 }); f.note(68, l.b + 14, "covered by parent digests");
});
