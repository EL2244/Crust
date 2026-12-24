import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "A holder announces, the asker waits a grace and asks with fingerprints of the votes that it holds, and the missing signatures come back." }, (f) => {
  const x0 = 96, d = 128, g = 64, top = 92, low = 252, held = [1, 1, 0, 1, 1, 0, 1];
  const X = [x0, x0 + d, x0 + d + g, x0 + 2 * d + g, x0 + 3 * d + g];
  const list = (x, y, cells, tone) => cells.forEach((c, i) =>
    f.rect(x + i * 13, y, 11, 20, { fill: c === 1 ? "stock" : c === 2 ? f.tone("public").fill : "bg", stroke: c === 2 ? "public" : c ? "stock" : "ink2", sw: 1.3, r: 2, dash: c ? undefined : "3 2", layer: "top" }));
  f.rect(X[1], top - 6, g, low - top + 12, { fill: "panel", r: 0, layer: "back" });
  for (const y of [top, low]) f.line([x0 - 16, y], [620, y], { stroke: "ink3", sw: 1, layer: "back" });
  f.party(44, top, "", { r: 15 }); f.party(44, low, "", { r: 15, idle: true });
  f.text(20, top - 56, "holder", { weight: 600 }); list(x0, top - 44, held.map(() => 1));
  f.text(20, low + 34, "asker", { weight: 600 }); list(x0, low + 24, held);
  f.arrow([X[0], top], [X[1], low], { sw: 1.2, gap: 3 });
  f.note(X[0] - 14, low - 34, "announce,\nabout 100 bytes", { size: SIZE.min });
  f.text(X[1] + g / 2, top + 22, "grace", { size: SIZE.min, anchor: "middle", weight: 600 });
  f.arrow([X[2], low], [X[3], top], { sw: 1.6, gap: 3 });
  f.note(X[2] + 58, low - 34, "ask, 8 bytes for\neach held vote", { size: SIZE.min });
  f.arrow([X[3], top], [X[4], low], { tone: "public", sw: 5, gap: 3 });
  f.note(X[3] + 76, top + 44, "the missing\nsignatures", { size: SIZE.min });
  list(X[4] - 46, low + 24, held.map((c) => c ? 1 : 2));
  f.note(X[4] - 2, low + 62, "digest matches", { size: SIZE.min, anchor: "middle" });
  const y = low + 104;
  f.brace([X[0], y], [X[1], y], "plain: one delay,\nthe whole list", { tone: "stock" });
  f.brace([X[1], y], [X[4], y], "the price in time: a grace and two delays");
});
