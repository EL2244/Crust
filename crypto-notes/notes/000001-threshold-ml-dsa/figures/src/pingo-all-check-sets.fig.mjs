import { figure } from "./kit.mjs";

// The family of five sets for seven parties with two corrupt.
export default figure({ alt: "Seven parties in columns and five sets of three in rows. Parties 1 and 6 are corrupt. Four sets hold one of them, and the set of parties 2, 3 and 4 is clean. Its members draw nonces, and any five parties that answer first check the proofs and send approval checks." }, (f) => {
  const sets = [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4], [5, 6, 7]], bad = [1, 6], X = (p) => 56 + 64 * p, Y = (i) => 96 + 44 * i;
  f.panel(X(1) - 34, Y(3) - 19, X(7) - X(1) + 68, 38, { tone: "public" });
  for (let p = 1; p <= 7; p++) { f.party(X(p), 40, String(p), { corrupt: bad.includes(p), r: 17 }); f.line([X(p), 62], [X(p), Y(4) + 20], { stroke: bad.includes(p) ? "ink" : "ink3", sw: bad.includes(p) ? 1.6 : 0.8, dash: bad.includes(p) ? undefined : "2 4", layer: "back" }); }
  sets.forEach((s, i) => { const clean = !s.some((p) => bad.includes(p));
    f.note(20, Y(i), "set " + (i + 1));
    for (const p of s) bad.includes(p) ? f.party(X(p), Y(i), "", { corrupt: true, r: 10 }) : f.circle(X(p), Y(i), 9, { fill: "secret", layer: "top" });
    f.text(X(7) + 46, Y(i), clean ? "**signs**" : "may fail", { size: 15, ...(clean ? { tone: "public" } : { color: "ink2" }) }); });
  f.brace([X(1) - 18, Y(4) + 28], [X(7) + 18, Y(4) + 28], "any five that answer check the proofs and send approval checks");
  f.legend(20, Y(4) + 84, 600, [["secret", "draws a nonce"]]);
});
