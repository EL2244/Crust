import { figure } from "./kit.mjs";
const T = String.raw;

// Eight coefficients. A dot at the left tick is a whole number, and a dot between ticks has the fraction one half.
export default figure({ alt: "Two signers each carry half of the hidden piece. With integer nonces, a response is a whole or a half number according to the parity of the challenge times the piece, so one response shows that parity. If both nonces carry the same random half from their pair key, each response shows a random pattern, and the two halves still add up to an integer." }, (f) => {
  const key = [1, 0, 1, 1, 0, 0, 1, 0], mask = [1, 1, 0, 1, 0, 1, 0, 0], x0 = 204, cw = 53, X = (j) => x0 + cw * j;
  const bits = (y, label, v, tone) => { f.text(24, y, label, { size: 15, tone, weight: 600 });
    v.forEach((b, j) => f.text(X(j) + 16, y, String(b), { size: 16, tone, weight: 600, anchor: "middle" })); };
  const grid = (y, label, v, tone) => { f.text(24, y, label, { size: 15 });
    v.forEach((b, j) => { f.line([X(j), y], [X(j) + 32, y], { stroke: "ink3", sw: 1.5 });
      for (const t of [0, 32]) f.line([X(j) + t, y - 7], [X(j) + t, y + 7], { stroke: "ink3", sw: 1.5 });
      f.circle(X(j) + 16 * b, y, 6.5, { fill: tone, stroke: "bg", sw: 1.5 }); }); };
  bits(26, T`parity of $c\,\mathbf{s}_U$`, key, "secret");
  f.panel(12, 50, 616, 126); f.text(24, 72, "Integer nonces: each response shows the parity", { weight: 600 });
  grid(112, T`fraction of $\mathbf{z}^{(1)}$`, key, "secret"); grid(150, T`fraction of $\mathbf{z}^{(2)}$`, key, "secret");
  f.panel(12, 190, 616, 208); f.text(24, 212, "A shared random half in both nonces", { weight: 600 });
  bits(250, "bits from the pair key", mask, "encrypted");
  const seen = key.map((b, j) => b ^ mask[j]);
  grid(292, T`fraction of $\mathbf{z}^{(1)}$`, seen, "public"); grid(330, T`fraction of $\mathbf{z}^{(2)}$`, seen, "public");
  grid(372, "their sum", key.map(() => 0), "ink2");
  f.line([x0 - 6, 351], [X(7) + 38, 351], { stroke: "rule", sw: 1 });
});
