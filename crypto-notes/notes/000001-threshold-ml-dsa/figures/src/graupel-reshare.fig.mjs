import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// A drawing over the reals with T' = 3 and N' = 5. Each polynomial is c0 + c1 x + c2 x^2, and off moves one point.
const DATA = { parties: 5, cases: [
  { c: [0.03, 0.62, -0.125], pass: true, title: "true shares", why: "passes" },
  { c: [0.72, -0.66, 0.105], title: "another secret", why: "fails: large at 0" },
  { c: [0.03, 0.62, -0.125], off: [3, -1.05], title: "a false point", why: "fails: off the curve" },
] };

export default figure({ alt: "The test of new shares. Each new party partly decrypts three public encryptions of zero with its share, weighs the result by random weights, adds a shared blind and publishes one value. True shares give points on one polynomial of low degree whose value at zero is small. A sharing of another secret gives a large value at zero, and a false point lies on no such polynomial." }, (f) => {
  f.text(20, 30, "new party $i$ publishes", { weight: 600 });
  const y1 = 76, a = f.value(20, y1, T`$\langle \text{weights},\ \mathsf{ct}_0 + \mathsf{ct}_1 \mathsf{ok}^{(i)}\rangle$`, "secret", { anchor: "start" });
  const b = f.value(a.r + 34, y1, T`blind$^{(i)}$`, "secret", { anchor: "start" }), c = f.value(620, y1, "point $i$", "public", { anchor: "end" });
  f.text(a.r + 17, y1, "$+$", { anchor: "middle" }); f.arrow(b.right, c.left);
  f.brace([a.l + 102, a.b + 2], [a.r - 8, a.b + 2], "encryptions of zero");

  const top = 156, pw = 190, ph = 250, gap = 15;
  DATA.cases.forEach((k, j) => {
    const x = 20 + j * (pw + gap), px = (t) => x + 26 + (pw - 44) * t / DATA.parties, mid = top + 142, py = (v) => mid - 84 * v, g = (t) => k.c[0] + k.c[1] * t + k.c[2] * t * t;
    f.panel(x, top, pw, ph, k.pass ? { tone: "public" } : {});
    f.text(x + pw / 2, top + 22, k.title, { weight: 600, anchor: "middle" });
    f.line([px(0), top + 46], [px(0), top + ph - 44], { stroke: "ink3", sw: 1 }); f.line([px(0), mid], [px(DATA.parties) + 8, mid], { stroke: "ink3", sw: 1 });
    f.rect(px(0) - 9, mid - 10, 18, 20, { fill: "bg", stroke: "public", sw: 1.8, r: 3 });
    f.poly(curve(g, 0, DATA.parties + 0.15).map(([t, v]) => [px(t), py(v)]), { open: true, stroke: k.pass ? "public" : "ink2", sw: 1.8, dash: k.off ? "4 4" : undefined });
    for (let i = 1; i <= DATA.parties; i++) {
      if (k.off && k.off[0] === i) { f.line([px(i), py(g(i))], [px(i), py(g(i) + k.off[1])], { stroke: "ink", sw: 1.2, dash: "2 3" }); f.party(px(i), py(g(i) + k.off[1]), "", { corrupt: true, r: 8 }); }
      else f.circle(px(i), py(g(i)), 5, { fill: "public", stroke: "bg", sw: 1.2, layer: "top" });
    }
    if (!k.off) f.circle(px(0), py(g(0)), 4.5, { fill: "ink", layer: "top" });
    f.text(x + pw / 2, top + ph - 22, k.why, { size: 15, anchor: "middle", weight: 600, tone: k.pass ? "public" : undefined, color: "ink" });
  });
  f.rect(20, top + ph + 14, 14, 16, { fill: "bg", stroke: "public", sw: 1.8, r: 3 });
  f.note(42, top + ph + 22, T`allowed at 0: under $2^{85}$, of $Q \approx 2^{167}$; degree below $T'$`);
});
