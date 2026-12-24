import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Two ways to add the errors of m reprogrammed points. A hybrid argument lays the steps end to end, for a distance of m times a step. In the projection argument each step is orthogonal to the distance so far, so the distance is at most the square root of m times a step." }, (f) => {
  const a = 62, m = 6;
  f.head(20, 24, "Hybrid over points");
  const y = 78, x0 = 40;
  for (let i = 0; i < m; i++) f.arrow([x0 + i * a * 1.5, y], [x0 + (i + 1) * a * 1.5, y], { tone: "budget", sw: 2.25, gap: 2 });
  f.circle(x0, y, 4, { fill: "ink" });
  f.brace([x0, y + 14], [x0 + m * a * 1.5, y + 14], T`distance at most $m \lVert a \rVert$`);
  f.head(20, 168, "Projections");
  const s = a * 1.5, O = [262, 392]; let p = [O[0] + s, O[1]], ang = 0; const pts = [p];
  for (let i = 1; i < m; i++) { ang += Math.atan(1 / Math.sqrt(i)); const r = s * Math.sqrt(i + 1); p = [O[0] + r * Math.cos(ang), O[1] - r * Math.sin(ang)]; pts.push(p); }
  for (let i = 0; i < m - 1; i++) { f.poly([O, pts[i], pts[i + 1]], { fill: i % 2 ? "panel" : f.tone("stock").fill, sw: 0, layer: "back" }); f.line(O, pts[i], { stroke: "ink3", sw: 1, dash: "4 4" }); }
  f.arrow(O, pts[0], { tone: "budget", sw: 2.25, gap: 2 });
  for (let i = 0; i < m - 1; i++) { f.arrow(pts[i], pts[i + 1], { tone: "budget", sw: 2.25, gap: 2 });
    const u = [(O[0] - pts[i][0]), (O[1] - pts[i][1])], v = [pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]], n = (w) => { const L = Math.hypot(w[0], w[1]); return [w[0] / L * 11, w[1] / L * 11]; }, U = n(u), V = n(v);
    f.poly([[pts[i][0] + U[0], pts[i][1] + U[1]], [pts[i][0] + U[0] + V[0], pts[i][1] + U[1] + V[1]], [pts[i][0] + V[0], pts[i][1] + V[1]]], { open: true, stroke: "ink2", sw: 1 }); }
  f.line(O, pts[m - 1], { stroke: "ink", sw: 2.6 });
  f.circle(O[0], O[1], 4, { fill: "ink", layer: "top" });
  f.text(110, 386, T`at most $\sqrt{m} \lVert a \rVert$`, { anchor: "middle", weight: 600 });
  f.note(420, 262, T`new error` + "\n" + T`$a = (1 - \Pi_L)\Psi$`, { width: 170, tone: "budget" });
  f.note(420, 340, T`old distance $\Pi_L(\Psi - \Phi)$ is orthogonal to it`, { width: 210 });
});
