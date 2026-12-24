import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// A drawing over the reals with N = 7 and f = 2. own is each party's private noise, and lies moves the false points.
const DATA = { parties: 7, c: [-0.55, 0.62, -0.072], dealt: [0.3, -0.11, 0.012], own: [0.56, -0.3, 0, 0.42, -0.6, 0, -0.34], lies: { 3: -0.62, 6: 0.55 } };

export default figure({ alt: "Decryption shares of seven parties, two of them corrupt. Above, each party adds noise of its own, so the points lie on no polynomial and a false point looks like noise. Below, the noise is dealt ahead as a sharing, so the five honest points lie on one polynomial of degree two, the false points fall off it, and its value at zero is decoded." }, (f) => {
  const w = 600, ph = 214, g = (c) => (t) => c[0] + c[1] * t + c[2] * t * t, base = g(DATA.c), both = (t) => base(t) + g(DATA.dealt)(t);
  const panel = (top, title, sub, good) => {
    const px = (t) => 74 + (w - 100) * t / DATA.parties, py = (v) => top + 152 - 62 * v, h = good ? both : base;
    f.panel(20, top, w, ph, good ? { tone: "public" } : {});
    f.text(36, top + 22, title, { weight: 600 }); f.note(604, top + 22, sub, { anchor: "end" });
    f.line([px(0), top + 50], [px(0), top + ph - 14], { stroke: "ink3", sw: 1 });
    f.poly(curve(h, 0, DATA.parties + 0.2).map(([t, v]) => [px(t), py(v)]), { open: true, stroke: good ? "public" : "ink3", sw: good ? 2.2 : 1.4, dash: good ? undefined : "4 4" });
    for (let i = 1; i <= DATA.parties; i++) {
      const lie = DATA.lies[i], v = h(i) + (lie !== undefined ? lie : good ? 0 : DATA.own[i - 1]);
      if (!good || lie !== undefined) f.line([px(i), py(h(i))], [px(i), py(v)], { stroke: good ? "ink" : "secret", sw: 1.6, dash: good ? "2 3" : undefined });
      if (good && lie !== undefined) f.party(px(i), py(v), "", { corrupt: true, r: 9 });
      else f.circle(px(i), py(v), 5.5, { fill: "public", stroke: "bg", sw: 1.2, layer: "top" });
    }
    if (good) { f.circle(px(0), py(h(0)), 6, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" }); f.text(px(0) + 16, py(h(0)) + 14, "decoded value", { size: 15, weight: 600 }); }
    else f.text(px(0) + 26, py(h(0)) + 6, "who lied?", { size: 15, weight: 600 });
  };
  panel(20, "each party adds its own noise", "no polynomial fits", false);
  panel(20 + ph + 16, "noise dealt ahead as a sharing", T`$2f + 1$ points agree`, true);
});
