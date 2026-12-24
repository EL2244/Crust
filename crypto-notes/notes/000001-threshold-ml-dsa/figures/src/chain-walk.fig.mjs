import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Epochs are grouped by term. The client steps from genesis to each handover, skips the epochs inside a term, and ends at the newest header." }, (f) => {
  const x0 = 52, w = 63, y = 116, h = 46, terms = [[0, 3, "0"], [3, 5, "1"], [5, 9, "2"]], X = (e) => x0 + e * w;
  terms.forEach(([a, b, k], i) => {
    f.rect(X(a) + 1, y - 8, (b - a) * w - 2, h + 44, { fill: i % 2 ? "bg" : "panel", stroke: "rule", sw: 1, r: 8, layer: "back" });
    f.text((X(a) + X(b)) / 2, y + h + 18, T`term of $K_` + k + "$", { size: SIZE.small, weight: 500, anchor: "middle" });
    for (let e = a; e < b; e++) for (let j = 0; j < 4; j++) { const turn = e === b - 1 && j === 3 && i < 2, tip = e === 8 && j === 1;
      if (e === 8 && j > 1) continue;
      f.rect(X(e) + 6 + j * 13.5, y + (turn || tip ? 2 : 10), 10.5, turn || tip ? h - 4 : h - 20, { fill: turn ? "ink" : tip ? "stock" : f.tone("stock").fill, stroke: turn ? "ink" : tip ? "stock" : "ink3", sw: 1, r: 2 }); }
  });
  f.rect(26, y + 2, 14, h - 4, { fill: "ink", r: 2 });
  const G = 33, t1 = X(2) + 6 + 3 * 13.5 + 5, t2 = X(4) + 6 + 3 * 13.5 + 5, tip = X(8) + 6 + 13.5 + 5;
  const hop = (a, b, s, k) => { f.arrow([a + 3, y - 6], [b - 3, y - 6], { bend: k, sw: 2.2, tone: "public", gap: 2 }); if (s) f.note((a + b) / 2, y - 6 + k * (b - a) / 2 - 14, s, { anchor: "middle", size: SIZE.min }); };
  hop(G, t1, "", -0.62); hop(t1, t2, "", -0.72); hop(t2, tip, "nothing read in between", -0.56);
  f.note(t1, y - 60, "handover", { anchor: "middle", size: SIZE.min }); f.note(t2, y - 60, "handover", { anchor: "middle", size: SIZE.min });
  f.note(X(1) + 32, y - 22, "an epoch", { anchor: "middle", size: SIZE.min }); f.path("M" + (X(1) + 6) + " " + (y + 5) + "v-5h51v5", { stroke: "ink2", sw: 1.2 });
  f.text(24, 28, "a client's walk", { weight: 600, tone: "public" });
  // what it reads
  const r = 256;
  const read = (x, cx, lines) => { f.line([x, y + h + 1], [x, r - 26], { stroke: "ink3", sw: 1, dash: "2 3" });
    f.rect(cx - 72, r - 26, 144, 14 + 22 * lines.length, { fill: "bg", stroke: "ink3", sw: 1.2, r: 6 });
    lines.forEach((s, i) => f.text(cx, r - 8 + 22 * i, s, { size: SIZE.small, weight: i ? 400 : 600, anchor: "middle" })); };
  read(G, 94, ["genesis", "$N$ entries"]);
  read(t1, (t1 + t2) / 2 - 2, ["each handover", "$T$ signatures", "and $N$ entries"]); f.line([t2, y + h + 1], [t2, r - 26], { stroke: "ink3", sw: 1, dash: "2 3" });
  read(tip, 546, ["a header", "$T$ votes"]);
});
