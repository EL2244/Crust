import { figure } from "./kit.mjs";
const T = String.raw;

// A tree whose rows all have one digest opens to either of two rows, and the transcript never reads the choice.
export default figure({ alt: "A Merkle tree in which every row has the same digest opens to row a or to row b at each position. The transcript hashes root and messages and draws all challenges. The rows come last and are not hashed, so the prover picks them to pass the final test." }, (f) => {
  const xs = Array.from({ length: 8 }, (_, i) => 96 + i * 64), ys = [34, 84, 134, 184], asked = { 1: "b", 4: "a", 6: "b" };
  let level = xs;
  const levels = [xs];
  while (level.length > 1) { level = level.filter((_, i) => i % 2 === 0).map((x, i) => (x + level[2 * i + 1]) / 2); levels.push(level); }
  for (let h = 0; h < 3; h++) levels[h].forEach((x, i) => {
    const on = Object.keys(asked).some((q) => q >> h === i);
    f.line([x, ys[3 - h]], [levels[h + 1][i >> 1], ys[2 - h]], { stroke: on ? "ink" : "ink3", sw: on ? 2 : 1.2, layer: "back" });
  });
  for (let h = 1; h < 3; h++) levels[h].forEach((x) => f.circle(x, ys[3 - h], 6, { fill: "bg", stroke: "ink2" }));
  f.value(levels[3][0], ys[0], "root", "public", { sign: false, size: 15, h: 30 });
  xs.forEach((x, i) => {
    f.value(x, ys[3], T`$d$`, "stock", { size: 15, w: 36, h: 30 });
    ["a", "b"].forEach((r, k) => {
      const pick = asked[i] === r;
      f.value(x, 228 + 36 * k, "$" + r + "$", pick ? "budget" : "plain", { size: 15, w: 36, h: 30, sw: pick ? 2.2 : 1, dash: pick ? undefined : "3 3" });
    });
  });
  f.text(16, ys[3], "digests", { size: 14, color: "ink2" });
  f.text(16, 246, "rows", { size: 14, color: "ink2" });
  const y = 366;
  f.panel(14, y - 46, 378, 84);
  f.text(26, y - 30, "the transcript", { size: 14, weight: 600 });
  const a = f.step(62, y + 8, "root", { size: 15 }), b = f.step(172, y + 8, "messages", { size: 15 }), c = f.step(310, y + 8, "all challenges", { size: 15 });
  const d = f.value(468, y + 8, T`pick $b, a, b$`, "budget", { size: 15, sw: 2.2, h: 36 }), e = f.gate(580, y + 8, "test", { size: 15 });
  f.text(468, y - 30, "not hashed", { size: 14, weight: 600, anchor: "middle" });
  f.arrow(a.right, b.left); f.arrow(b.right, c.left); f.arrow(c.right, d.left); f.arrow(d.right, e.left);
});
