import { figure, SIZE, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One view of Simplex gives each vote a single message. A threshold ML-DSA signer of the usual kind needs two or more dependent rounds after the message is known." }, (f) => {
  const x0 = 76, d = 128, X = (i) => x0 + 26 + i * d, lanes = [66, 112, 158, 204];
  // time grid, in message delays
  for (let i = 0; i <= 4; i++) f.line([X(i), 40], [X(i), 462], { stroke: "rule", sw: 1, layer: "back" });
  f.rect(X(1), 40, d, 422, { fill: f.tone("stock").fill, r: 0, layer: "back" });
  f.head(20, 20, "Simplex, one view", { size: SIZE.label });
  lanes.forEach((y, i) => { f.line([x0, y], [620, y], { stroke: "ink3", sw: 1, layer: "back" }); f.party(44, y, String(i + 1), { r: 14 }); });
  lanes.slice(1).forEach((y) => f.arrow([X(0), lanes[0]], [X(1), y], { sw: 1.3, gap: 4 }));
  const quorum = [[0, 1, 2], [1, 2, 3], [0, 2, 3], [0, 1, 3]];
  for (const c of [1, 2]) lanes.forEach((y, i) => lanes.forEach((z, j) => { const inq = quorum[(j + (c - 1) * 2) % 4].includes(i);
    f.line([X(c) + 4, y], [X(c + 1) - 22, z], { stroke: inq ? "stock" : "ink3", sw: inq ? 1.3 : 1, dash: inq ? undefined : "2 4" }); }));
  for (const c of [1, 2]) lanes.forEach((z, j) => { const q = quorum[(j + (c - 1) * 2) % 4];
    f.rect(X(c + 1) - 22, z - 13, 22, 26, { fill: "bg", stroke: "stock", sw: 1.3, r: 3, layer: "top" });
    for (let i = 0; i < 4; i++) f.rect(X(c + 1) - 18, z - 10 + i * 5.4, 14, 3.6, { fill: q.includes(i) ? "stock" : "rule", r: 1, layer: "top" }); });
  ["propose", "notarize", "finalize"].forEach((s, i) => f.text(X(i) + d / 2, 234, s, { size: SIZE.small, weight: 600, anchor: "middle" }));
  f.note(X(3) + 12, 135, "each forms its own certificate, from its own quorum", { width: 116, size: SIZE.min, halo: true });
  // the signer
  const y = 300;
  f.line([20, 262], [620, 262], { stroke: "ink3", sw: 1, dash: "4 4" });
  f.head(20, 284, "a threshold signer", { size: SIZE.label });
  const a = y + 34, b = y + 104;
  f.line([x0, a], [620, a], { stroke: "ink3", sw: 1, layer: "back" }); f.line([x0, b], [620, b], { stroke: "ink3", sw: 1, layer: "back" });
  f.rect(30, a - 13, 28, 26, { fill: "bg", stroke: "ink2", dash: "4 3", r: 4 }); for (const k of [-9, 0, 9]) f.party(44 + k, b, "", { r: 10 });
  f.value(X(0) + d / 2, (a + b) / 2, "fix signers,\ncommit", "shared", { size: SIZE.min, stack: false, sign: false, h: 44 });
  f.note(x0 - 8, a - 12, "coordinator", { size: SIZE.min, halo: true }); f.note(x0 - 2, b + 14, "parties", { size: SIZE.min, halo: true });
  const h = d / 2;
  f.arrow([X(1), b], [X(2), a], { tone: "public", sw: 1.8, gap: 3 }); f.text(X(1) + h - 14, (a + b) / 2 - 14, T`$\mathbf{w}$`, { anchor: "end" });
  f.arrow([X(2), a], [X(3) - 14, b - 12], { tone: "public", sw: 1.8, gap: 3 }); f.text(X(2) + h + 6, (a + b) / 2 - 18, T`$c$`);
  const g = f.gate(X(3), b, "", { w: 46, h: 30, hard: true }); f.badge(g.cx, g.cy, O.reject, { under: f.c.obstacle.fill, r: 10 });
  f.arrow([X(3) + 14, b - 12], [X(4), a], { tone: "shared", sw: 1.8, gap: 3 }); f.text(X(3) + h - 6, (a + b) / 2 - 18, T`$\mathbf{z}$`, { anchor: "end" });
  f.arrow([g.cx, g.b], [X(1) + 8, b + 4], { via: [[g.cx, b + 36], [X(1) + 8, b + 36]], dash: true, sw: 1.3 });
  f.note(X(2) + h - 4, b + 36, "rejected: again", { anchor: "middle", halo: true, size: SIZE.min });
  f.brace([X(1), 462], [X(2), 462], "the room for a vote:\none message", { tone: "stock" });
});
