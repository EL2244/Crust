import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Five shares of a key at threshold three. If public data pin each share, the polynomial is fixed from the start and a reduction must guess which shares will leak. If commitments can be opened to any value, shares are drawn when they leak, and after two leaks every key still fits." }, (f) => {
  const W = 294, top = 14, H = 318, xs = (x0, i) => x0 + 42 + 44 * i;
  const curve = (x0, g, o) => f.poly(Array.from({ length: 53 }, (_, j) => { const u = j / 10; return [xs(x0, u), g(u)]; }), { open: true, ...o });
  const base = top + 232, through = (k) => (u) => 150 + top + k * (u - 2) * (u - 4) - 12 * (u - 2);
  [20, 326].forEach((x0, side) => {
    f.panel(x0, top, W, H);
    f.head(x0 + W / 2, top + 24, side ? "commitments that pin nothing" : "public images pin shares", { anchor: "middle" });
    f.line([xs(x0, -0.4), base], [xs(x0, 5.3), base], { stroke: "ink3" });
    f.line([xs(x0, 0), top + 52], [xs(x0, 0), base + 5], { stroke: "ink3", dash: "3 4" });
    f.note(xs(x0, 0), base + 20, "key", { anchor: "middle" });
    for (let i = 1; i <= 5; i++) f.party(xs(x0, i), base + 22, String(i), { r: 13, corrupt: i === 2 || i === 4 });
    const ks = side ? [-9, -4, 1, 5.5] : [-4];
    ks.forEach((k) => { curve(x0, through(k), { stroke: "shared", sw: side ? 1.5 : 2.2, dash: side ? "5 4" : undefined }); f.circle(xs(x0, 0), through(k)(0), 5, { fill: "bg", stroke: "shared", sw: 1.8 }); });
    for (const i of side ? [2, 4] : [1, 2, 3, 4, 5]) f.circle(xs(x0, i), through(-4)(i), 6, i === 2 || i === 4 ? { fill: "bg", stroke: "public", sw: 3 } : { fill: "secret", stroke: "secret" });
    f.note(x0 + W / 2, top + H - 24, side ? "draw a share when it leaks" : T`guess the leaks: 1 in $\binom{5}{2}$`, { anchor: "middle" });
  });
  f.legend(20, top + H + 12, 600, [["public", "leaked share"], ["secret", "share fixed at key generation"]]);
});
