import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Top: in one view of Simplex, threshold BLS gives a short certificate, a seed and a timelock key at the moment when the votes combine, under one long-term key that is reshared each epoch. Bottom: with ML-DSA the votes form a list of 17 signatures at that moment, or open two locks on one signature under a short-lived key. Seeds and timelock keys are prepared an epoch ahead, and the short certificate and the long-term key come after finality, beside consensus." }, (f) => {
  const Z = [[12, 200], [222, 196], [428, 200]], mid = Z.map(([x, w]) => x + w / 2), vote = mid[1];
  const line = (y) => { f.arrow([24, y], [622, y], { color: "ink3", gap: 0 }); f.note(618, y + 20, "time", { anchor: "end" });
    for (const [x, s] of [[vote - 78, "propose"], [vote, "votes"], [vote + 78, "final"]]) { f.circle(x, y, 5, { fill: s === "votes" ? "ink" : "bg", stroke: "ink", sw: 1.8, layer: "top" }); f.text(x, y + 20, s, { size: SIZE.small, anchor: "middle", weight: s === "votes" ? 600 : 400 }); } };

  // Threshold BLS.
  f.panel(12, 12, 616, 196); f.text(28, 36, "Threshold BLS: all at the vote, under one key", { weight: 600 });
  line(80);
  const gifts = [["seed", 92], ["timelock key", 216], ["48 B certificate", 378], ["long-term key", 540]].map(([s, x]) => f.value(x, 170, s, "plain", { size: SIZE.small, dash: "4 3" }));
  f.note(gifts[3].cx, gifts[3].t - 8, "reshared each epoch", { anchor: "middle", v: "bottom", size: SIZE.min });
  for (const g of gifts.slice(0, 3)) f.arrow([vote, 114], g.top, { via: [[vote, 132], [g.cx, 132]], color: "ink3", gap: 2 });

  // ML-DSA.
  const Y = 272, H = 262;
  const head = [["Prepare ahead", "an epoch early", "seed"], ["At the vote", "one message each", "stock"], ["Sign or prove afterwards", "beside consensus", "stock"]];
  Z.forEach(([x, w], i) => { f.panel(x, Y, w, H, i === 1 ? { stroke: "ink", sw: 1.5 } : {}); f.text(mid[i], Y + 26, head[i][0], { size: 15, weight: 600, anchor: "middle" }); f.note(mid[i], Y + 50, head[i][1], { anchor: "middle" }); });
  line(Y + H + 30);
  const item = (i, y, chips, s) => { const b = f.chips(Z[i][0] + 2, y, Z[i][1] - 4, chips, { anchor: "middle", gap: 5 }); f.note(mid[i], b.b + 6, s, { anchor: "middle", v: "top", width: Z[i][1] - 20, size: SIZE.min }); return b; };
  item(0, Y + 76, [["Varve", "seed"]], "one shared secret per view");
  item(0, Y + 166, [["timelock keys", "seed"]], "one ML-KEM key per validator and view");
  item(1, Y + 76, [["list of votes", "list"]], "17 standard signatures, 56\u00a0kB, give finality");
  item(1, Y + 166, [["Freshet", "short"]], "or one, 3.4 kB, under a short-lived key");
  item(2, Y + 76, [["Moraine", "aggregate"]], "one proof of the list");
  item(2, Y + 166, [["Gyre", "gyre"], ["Moulin", "moulin"]], "one key signs final blocks");

  // Where each gift goes.
  const o = { color: "ink2", dash: true, gap: 3 };
  f.arrow(gifts[0].bottom, [gifts[0].cx, Y], o); f.arrow(gifts[1].bottom, [150, Y], { ...o, via: [[gifts[1].cx, 238], [150, 238]] });
  f.arrow([gifts[2].cx - 30, gifts[2].b], [gifts[2].cx - 30, Y], o);
  f.arrow([gifts[2].cx + 30, gifts[2].b], [484, Y], { ...o, via: [[gifts[2].cx + 30, 238], [484, 238]] }); f.arrow(gifts[3].bottom, [gifts[3].cx, Y], o);
  f.text(282, 246, "With ML-DSA", { weight: 600, anchor: "middle" });
});
