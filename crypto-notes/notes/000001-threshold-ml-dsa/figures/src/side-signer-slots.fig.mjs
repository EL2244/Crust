import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Four validators each coordinate their own slots, under a short-lived key that a partner shares, and both holders of a key sign. The root key signs a tree of all keys once, covers a new set of keys after a handover, and then moves to the new committee." }, (f) => {
  const n = 14, x0 = 172, dx = 31, turn = 9, X = (i) => x0 + i * dx + (i > turn ? 24 : 0), y0 = 104, dy = 44, Y = (r) => y0 + r * dy, yr = Y(3) + 92;
  f.panel(20, 22, 600, 50);
  f.text(34, 47, "final blocks", { weight: 600, size: SIZE.small });
  for (let i = 0; i < n; i++) { f.rect(X(i) - 8, 35, 16, 24, { fill: i === turn ? "ink" : f.tone("stock").fill, stroke: i === turn ? "ink" : "ink3", sw: 1, r: 2 });
    f.line([X(i), 62], [X(i), Y(3) + 16], { stroke: "rule", sw: 1, layer: "back" }); }
  f.note(X(turn), 10, "handover", { size: SIZE.min, anchor: "middle" });
  for (let r = 0; r < 4; r++) { f.text(34, Y(r), "keys of " + (r + 1), { size: SIZE.small });
    for (const [a, b] of [[0, turn], [turn + 1, n - 1]]) f.rect(X(a) - 13, Y(r) - 12, X(b) - X(a) + 26, 24, { fill: f.tone("budget").fill, stroke: "budget", sw: 1, r: 12 }); }
  for (let i = 0; i < n; i++) if (i !== turn) f.marker(X(i), Y(i % 4), "short", { r: 6.5, hollow: i === 6 });
  f.arrow([X(7) - 6, Y(3) - 9], [X(6) + 6, Y(2) + 9], { tone: "public", sw: 1.4, dash: "2 3", gap: 0 });
  const a = f.value(X(3), yr, "root key,\nold holders", "shared"), b = f.value(X(11) + 12, yr, "root key,\nnew holders", "shared");
  f.arrow(a.right, b.left, { tone: "shared", label: "then moves" });
  const y = Y(3) + 30, s = { stroke: "shared", sw: 1.6 };
  f.line([a.cx, a.t - 6], [a.cx, y], s); f.line([X(0) - 22, y], [X(turn + 1) - 22, y], s);
  for (const x of [X(0) - 13, X(turn + 1) - 13]) { f.line([x - 9, y], [x - 9, Y(0)], s); for (let r = 0; r < 4; r++) f.line([x - 9, Y(r)], [x, Y(r)], s); }
  f.note(a.cx + 10, y + 16, "signs each tree of keys once", { size: SIZE.min });
  const l = f.legend(22, yr + 46, 300, [["short", "signed"]]);
  f.marker(124, l.t + 9, "short", { r: 5.5, hollow: true }); f.text(139, l.t + 9, "missed", { size: SIZE.small, color: "ink2" });
  f.arrow([330, l.t + 9], [294, l.t + 9], { tone: "public", sw: 1.4, dash: "2 3", gap: 0 }); f.note(338, l.t + 9, "covered by the parent digest");
});
