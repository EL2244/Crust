import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Five dealers draw two lots each, and dealers 4 and 5 are corrupt. A matrix with four rows holds plus and minus signs and blanks, with at most one sign for each dealer in a row. Each row adds lots into one nonce. The six columns of the honest dealers are outlined: six hidden lots give four nonces." }, (f) => {
  const M = [[0, 0, 1, 0, 0, -1, 0, 1, 0, 1], [0, 1, -1, 0, 0, 0, 1, 0, 1, 0], [1, 0, 0, 0, -1, 0, 0, -1, 1, 0], [1, 0, 0, -1, 0, 1, -1, 0, 0, 0]];
  const x = (c) => 140 + 42 * c + 18 * Math.floor(c / 2), Y = [150, 192, 234, 276], bad = (a) => a >= 3;
  f.panel(20, 16, 600, 330);
  f.note(36, 48, "dealers", { weight: 600 });
  f.note(36, 98, "lots", { weight: 600 });
  for (let a = 0; a < 5; a++) {
    f.party((x(2 * a) + x(2 * a + 1)) / 2, 48, String(a + 1), { corrupt: bad(a), r: 16 });
    for (const c of [2 * a, 2 * a + 1]) bad(a) ? f.circle(x(c), 98, 7, { stroke: "ink2", sw: 1.6, dash: "2.5 2.5" }) : f.sign(x(c), 98, "secret", 8);
  }
  f.rect(x(0) - 26, 124, x(5) - x(0) + 52, 178, { stroke: "secret", sw: 2.2, r: 8 });
  Y.forEach((y, j) => {
    f.value(68, y, T`$\mathbf{y}_${j + 1}$`, "shared", { w: 62, stack: false });
    M[j].forEach((v, c) => { f.rect(x(c) - 16, y - 16, 32, 32, { stroke: "ink3", sw: 0.7, r: 4, opacity: 0.55 });
      if (v) f.text(x(c), y, v > 0 ? "$+$" : "$-$", { anchor: "middle", size: 20, color: bad(c >> 1) ? "ink3" : "ink" }); });
  });
  f.note(36, 325, "nonces", { weight: 600 });
  f.text((x(0) + x(5)) / 2, 325, "six hidden lots, four nonces", { anchor: "middle", tone: "secret", weight: 600 });
  f.note((x(6) + x(9)) / 2, 325, "known to the adversary", { anchor: "middle" });
});
