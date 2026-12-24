import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Secret signs sit on a grid of points. Each entry of the nonce reads the signs along one line, and two lines share at most one point, so a sign serves one entry in each direction." }, (f) => {
  const Q = 7, K = 7, x0 = 64, y0 = 52, dx = 56, dy = 38, P = (k, y) => [x0 + dx * k, y0 + dy * (Q - 1 - y)];
  f.panel(20, 14, 600, 336);
  const lines = [[0, 3], [1, 0], [2, 4]];
  lines.forEach(([a, b]) => { for (let k = 0; k + 1 < K; k++) { const y = (b + a * k) % Q, z = (b + a * (k + 1)) % Q;
    if (z === y + a) f.line(P(k, y), P(k + 1, z), { stroke: "shared", sw: 3 }); else f.line(P(k, y), P(k + 1, z), { stroke: "shared", sw: 1.2, dash: "2 5" }); } });
  let s = 11; const next = () => (s = (s * 37 + 17) % 101) % 2;
  for (let k = 0; k < K; k++) for (let y = 0; y < Q; y++) { const [x, yy] = P(k, y), on = lines.filter(([a, b]) => (b + a * k) % Q === y).length;
    f.circle(x, yy, on > 1 ? 12 : 9, { fill: on ? f.tone("shared").fill : "bg", stroke: on > 1 ? "ink" : on ? "shared" : "ink3", sw: on > 1 ? 2.6 : 1.2 });
    const plus = next(); f.line([x - 4, yy], [x + 4, yy], { stroke: on ? "ink" : "ink3", sw: 1.5 }); if (plus) f.line([x, yy - 4], [x, yy + 4], { stroke: on ? "ink" : "ink3", sw: 1.5 }); }
  f.brace(P(0, 0).map((v, i) => v + [-12, 18][i]), P(1, 0).map((v, i) => v + [12, 18][i]), "short sum");
  f.brace(P(2, 0).map((v, i) => v + [-12, 18][i]), P(6, 0).map((v, i) => v + [12, 18][i]), "long sum");
  lines.forEach(([a, b]) => { const p = P(K - 1, (b + a * (K - 1)) % Q), v = f.value(526, p[1], "entry, direction " + a, "shared", { size: SIZE.small, stack: false, h: 30 }); f.arrow([p[0] + 12, p[1]], v.left, { tone: "shared" }); });
  f.note(520, 300, "entry = short × long / 4", { anchor: "middle" });
});
