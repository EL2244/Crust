import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Four dealers draw two lots each, and dealer 4 is corrupt. Two nonce lines add one lot of each dealer with signs. Two test lines split the eight lots between them and are opened first. The second lot of dealer 4 is false and enters both nonces and the first test line. That line fails and the other passes, so the batch is dropped before any nonce is used." }, (f) => {
  const M = [[0, 1, -1, 0, 1, 0, 0, 1], [1, 0, -1, 0, 0, -1, 0, 1], [1, 0, 0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 0, 1, 1, 0]];
  const x = (c) => 158 + 40 * c + 16 * Math.floor(c / 2), Y = [156, 198, 262, 304], bad = (a) => a === 3, F = 7;
  f.panel(20, 16, 600, 356);
  f.note(36, 48, "dealers", { weight: 600 });
  f.note(36, 98, "lots", { weight: 600 });
  for (let a = 0; a < 4; a++) {
    f.party((x(2 * a) + x(2 * a + 1)) / 2, 48, String(a + 1), { corrupt: bad(a), r: 16 });
    for (const c of [2 * a, 2 * a + 1]) bad(a) ? f.circle(x(c), 98, 7, { stroke: "ink2", sw: 1.6, dash: "2.5 2.5" }) : f.sign(x(c), 98, "secret", 8);
  }
  f.rect(x(F) - 17, 80, 34, 244, { stroke: "ink", sw: 2, r: 8, dash: "5 4" });
  f.note(x(F) + 26, 98, "false lot", { weight: 600, color: "ink" });
  f.line([36, 230], [x(F) - 24, 230], { stroke: "ink3", sw: 1 });
  const name = [T`$\mathbf{y}_1$`, T`$\mathbf{y}_2$`, "test\u00a01", "test\u00a02"], end = ["spoiled", "spoiled", "fails", "passes"];
  Y.forEach((y, j) => {
    f.value(82, y, name[j], j < 2 ? "shared" : "public", { w: 92, stack: false });
    M[j].forEach((v, c) => v ? f.text(x(c), y, v > 0 ? "$+$" : "$-$", { anchor: "middle", size: 20, color: "ink" }) : f.circle(x(c), y, 1.6, { fill: "ink3" }));
    f.note(x(F) + 26, y, end[j], { weight: j === 2 ? 700 : 400, color: j === 2 ? "ink" : "ink2" });
  });
  f.note(320, 350, "the tests open first and hold each lot once, so this batch never signs", { anchor: "middle" });
});
