import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Rows of 25 cells. After a restart 8 points are left where 9 are needed. With a clone, each branch of a fork counts 17 parties." }, (f) => {
  const x0 = 24, w = 19, g = 2.4, h = 26, X = (i) => x0 + i * (w + g);
  const style = { hold: { fill: "shared" }, late: { stroke: "ink3", sw: 1.2, dash: "3 2" }, lost: { fill: "bg", stroke: "shared", sw: 1.6 }, bad: { fill: "secret" }, mute: { fill: f.tone("secret").fill, stroke: "secret", sw: 1.2, dash: "3 2" }, twin: { fill: "budget", stroke: "ink", sw: 1.6 } };
  const row = (y, parts, total, sub) => { let i = 0;
    for (const [k, c, s] of parts) { for (let j = 0; j < c; j++) f.rect(X(i + j), y, w, h, { ...style[k], r: 3 });
      if (s) f.note((X(i) + X(i + c - 1) + w) / 2, y + h + 14, s, { size: SIZE.min, anchor: "middle" }); i += c; }
    f.text(620, y + 6, total, { weight: 700, anchor: "end", size: SIZE.small }); f.note(620, y + 26, sub, { size: SIZE.min, anchor: "end" }); };
  f.text(x0, 24, "a restart, with values in memory alone", { weight: 600 });
  row(44, [["hold", 8, "8 hold a point"], ["lost", 1], ["late", 8, "8 came late"], ["mute", 8, "8 corrupt, silent"]], "8 of 9", "stuck");
  for (const s of [1, -1]) f.line([X(8) + 4, 57 - s * 7], [X(8) + w - 4, 57 + s * 7], { stroke: "ink", sw: 2, layer: "top" });
  f.line([20, 112], [620, 112], { stroke: "rule", sw: 1 });
  f.text(x0, 138, "a clone, with values on file, on a fork", { weight: 600 });
  row(158, [["hold", 8, "8 honest"], ["twin", 1], ["late", 8, "cut off"], ["bad", 8, "8 corrupt"]], "17", "block B");
  row(226, [["late", 8, "cut off"], ["twin", 1], ["hold", 8, "the other 8"], ["bad", 8, "the same 8"]], "17", "block B′");
  f.line([X(8) + w / 2, 186], [X(8) + w / 2, 224], { stroke: "ink", sw: 1.4, dash: "2 3" });
  f.note(x0, 296, "The marked validator runs twice, so one nonce meets two challenges.", { size: SIZE.min });
});
