import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Every validator sends every list to every other, against thin announcements and one answer sent to the validator that missed votes." }, (f) => {
  const n = 7, R = 104, cy = 176, at = (cx, i) => [cx + R * Math.sin(2 * Math.PI * i / n), cy - R * Math.cos(2 * Math.PI * i / n)];
  const A = 152, B = 452, lag = 3, from = 6;
  f.text(A, 26, "every list to everyone", { weight: 600, anchor: "middle" }); f.text(B, 26, "announced lists", { weight: 600, anchor: "middle" });
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
    f.line(at(A, i), at(A, j), { stroke: "stock", sw: 7, opacity: 0.55, cap: "butt" });
    if (!(i === lag && j === from)) f.line(at(B, i), at(B, j), { stroke: "ink3", sw: 1 }); }
  const p = at(B, from), q = at(B, lag), u = [(q[0] - p[0]), (q[1] - p[1])], L = Math.hypot(...u), e = (t) => [p[0] + u[0] * t / L, p[1] + u[1] * t / L];
  f.arrow(e(18), e(L - 16), { tone: "stock", sw: 7, gap: 0 });
  for (let i = 0; i < n; i++) { f.party(...at(A, i), "", { r: 15 }); f.party(...at(B, i), "", { r: 15, idle: i === lag }); }
  f.note(q[0] + 22, q[1] + 14, "missed votes,\nasks a holder", { size: SIZE.min });
  // bars: bytes that one of 25 validators sends in a view (code/calc/chain/sizes.py flood-votes-25 flood-lists-25)
  const y = 334, x0 = 22, W = 596, votes = 2 * 24 * 3309, lists = 2 * 24 * (17 * 3309 + 6), px = (v) => W * v / (votes + lists), h = 26;
  f.line([20, y - 16], [620, y - 16], { stroke: "rule", sw: 1 });
  f.note(x0, y + 2, "what one of 25 validators sends in a view", { weight: 600 });
  const bar = (yy, all) => { f.rect(x0, yy, px(votes), h, { fill: "stock", r: 2 });
    if (all) { f.rect(x0 + px(votes) + 2, yy, px(lists) - 2, h, { fill: f.tone("stock").fill, stroke: "stock", sw: 1.2, r: 2 }); f.text(x0 + px(votes) + px(lists) / 2, yy + h / 2, "48 lists, 2.7 MB", { size: SIZE.small, anchor: "middle" }); }
    else { f.rect(x0 + px(votes) + 2, yy, 2, h, { fill: "ink3", r: 0 }); f.text(x0 + px(votes) + 14, yy + h / 2, "48 votes, 159 kB, and 48 announcements", { size: SIZE.small }); } };
  bar(y + 22, true); bar(y + 58, false);
});
