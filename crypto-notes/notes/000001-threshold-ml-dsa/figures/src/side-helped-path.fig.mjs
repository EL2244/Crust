import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Five holders stand on a path, signers at both ends and in the middle, helpers between them. Each pair of neighbours shares a piece, and the three signers share a fifth. Ahead of the message a helper sends one whole commitment for its two pieces and a signer a third of one. After the message only the signers send, each a whole response. If both helpers are corrupt the piece of the signers stays hidden, and in any other case a pair does." }, (f) => {
  const X = [195, 290, 385, 480, 575], name = ["S", "H", "S", "H", "S"];
  const row = (y, bad, good) => {
    for (let i = 0; i < 4; i++) {
      f.line([X[i] + 18, y], [X[i + 1] - 18, y], { stroke: good === i ? "public" : "ink3", sw: good === i ? 3 : 1.4 });
      f.sign((X[i] + X[i + 1]) / 2, y, "secret", 6);
    }
    const c = good === 4 ? "public" : "ink3", w = good === 4 ? 3 : 1.4;
    f.path("M" + X[0] + " " + (y - 18) + "V" + (y - 34) + "H" + X[4] + "V" + (y - 18), { stroke: c, sw: w });
    f.line([X[2], y - 34], [X[2], y - 18], { stroke: c, sw: w });
    f.sign(X[1], y - 34, "secret", 6);
    X.forEach((x, i) => f.party(x, y, name[i], { corrupt: bad.includes(i), r: 16 }));
  };
  f.panel(10, 12, 620, 196);
  f.text(24, 78, "both helpers corrupt", { width: 130 });
  row(78, [1, 3], 4);
  f.text(24, 170, "a signer and a helper corrupt", { width: 130 });
  row(170, [0, 3], 1);

  f.panel(10, 222, 620, 150);
  f.text(24, 270, "commitment, sent ahead", { width: 130 });
  f.text(24, 336, "response, sent after", { width: 130 });
  X.forEach((x, i) => {
    const bar = (y, share, tone) => { f.rect(x - 31, y - 11, 62, 22, { stroke: "ink3", sw: 1, r: 3, dash: "3 3" }); if (share) f.rect(x - 31, y - 11, 62 * share, 22, { fill: tone, sw: 0, r: 3 }); };
    bar(270, i % 2 ? 1 : 1 / 3, "public");
    if (i % 2) f.text(x, 336, "away", { anchor: "middle" }); else bar(336, 1, "public");
  });
});
