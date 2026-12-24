import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Two rings of 25 validators. A set of 17 leaves out a run of 8. A slow pair 5 apart can be left out together, and a slow pair 9 apart cannot." }, (f) => {
  const n = 25, R = 108, cy = 178;
  const ring = (cx, slow, from, head, foot) => {
    const at = (i, r = R) => [cx + r * Math.sin(2 * Math.PI * i / n), cy - r * Math.cos(2 * Math.PI * i / n)];
    const out = (i) => ((i - from + n) % n) < 8, a = at(from - 0.45, R + 20), b = at(from + 7.45, R + 20);
    f.path("M" + a + "A" + (R + 20) + " " + (R + 20) + " 0 0 1 " + b, { stroke: "ink3", sw: 1.6, dash: "4 3" });
    for (let i = 0; i < n; i++) { const s = slow.includes(i), o = out(i);
      f.circle(...at(i), s ? 10 : 8, s ? { fill: "budget", stroke: "ink", sw: 1.8 } : o ? { fill: "bg", stroke: "ink3", sw: 1.3, dash: "2 2" } : { fill: f.tone("shared").fill, stroke: "shared", sw: 1.6 }); }
    f.text(cx, 26, head, { weight: 600, anchor: "middle" });
    f.text(cx, cy - 12, foot[0], { weight: 700, anchor: "middle" }); f.note(cx, cy + 14, foot[1], { anchor: "middle", size: SIZE.min });
  };
  ring(166, [2, 7], 1, "slow pair, 5 apart", ["signs", "this set leaves\nboth out"]);
  ring(474, [2, 11], 1, "slow pair, 9 apart", ["waits", "each set holds\none of them"]);
  const y = 344, key = (x, o, s) => { f.circle(x, y, 8, o); f.note(x + 16, y, s, { size: SIZE.min }); };
  key(92, { fill: f.tone("shared").fill, stroke: "shared", sw: 1.6 }, "in the set of 17");
  key(276, { fill: "bg", stroke: "ink3", sw: 1.3, dash: "2 2" }, "left out, a run of 8");
  key(480, { fill: "budget", stroke: "ink", sw: 1.8 }, "slow");
});
