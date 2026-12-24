import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A strip of real attempts above a strip of simulated ones, with the accepted frame taken from a standard signer." }, (f) => {
  const x0 = 92, w = 100, gap = 7, h = 74, fails = [[2], [5, 7], [1], [], [4]];
  const frame = (i, y, real) => {
    const x = x0 + i * (w + gap), pass = fails[i].length === 0, tone = pass ? (real ? "public" : "stock") : real ? "shared" : "plain";
    const b = f.rect(x, y, w, h, { fill: pass ? f.tone(tone).fill : "panel", stroke: pass ? f.tone(tone).line : "ink3", sw: pass ? 2 : 1.2, r: 6 });
    f.text(b.cx, y + 20, pass ? T`$(\tilde{c}, \mathbf{z}, \mathbf{h})$` : T`$\mathbf{w}_1,\ c$`, { anchor: "middle" });
    for (let k = 0; k < 9; k++) {
      const cx = x + 14 + k * 9, bad = fails[i].includes(k);
      if (bad) f.marker(cx, y + 50, "dead", { r: 4.5, color: f.c.ink }); else f.circle(cx, y + 50, 2.2, { fill: "ink3" });
    }
    return b;
  };
  f.text(20, 67, "real", { weight: 600 }); f.text(20, 221, "simulated", { weight: 600, size: 14 });
  const top = [0, 1, 2, 3, 4].map((i) => frame(i, 30, true)), low = [0, 1, 2, 3, 4].map((i) => frame(i, 184, false));
  f.note(x0, 14, T`hidden $\mathbf{y}$, $\mathbf{w} = \mathbf{A}\mathbf{y}$, tests on shares`);
  for (const i of [0, 1, 2, 4]) f.arrow(top[i].bottom, low[i].top, { both: true, dash: true, label: i === 1 ? T`within $\varepsilon/2$` : undefined, side: "on" });
  f.arrow(top[3].bottom, low[3].top, { both: true, tone: "stock", label: "equal", side: "on" });
  f.brace([low[0].l, low[0].b + 6], [low[2].r, low[0].b + 6], T`$\mathbf{w}$ and $\mathbf{z}$ drawn apart; no key`);
  const s = f.step(low[3].cx + 30, 316, "standard signer", { tone: "stock" });
  f.arrow([low[3].cx, s.t], low[3].bottom, { tone: "stock" });
});
