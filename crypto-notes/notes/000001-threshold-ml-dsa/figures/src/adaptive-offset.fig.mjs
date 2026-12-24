import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Above, short pieces with public images: the planted value sits at a named party, and the proof fails if that party is corrupted. Below, masks that sum to zero: as parties are corrupted, one mask is set late and the planted value stays with the survivors." }, (f) => {
  const X = [112, 320, 528], tri = (cx, y) => ({ 1: [cx, y], 2: [cx - 62, y + 98], 3: [cx + 62, y + 98] });
  const delta = (p, o = {}) => { f.circle(p[0], p[1], 14, { fill: "ink", stroke: "bg", sw: 2, layer: "top" }); f.text(p[0], p[1], T`$\star$`, { anchor: "middle", size: 20, color: "bg", ...o }); };
  f.head(20, 26, "Pinned: each short piece has a public image");
  const ya = 82;
  for (const [i, x] of [[1, 70], [2, 170], [3, 270]]) { f.party(x, ya, String(i), { r: 18 }); f.value(x, ya + 52, T`$\mathbf{t}^{(${i})}$`, "public", { size: 15 }); }
  delta([270 + 24, ya - 20]);
  f.arrow([322, ya + 16], [372, ya + 16], { label: "corrupt 3" });
  for (const [i, x] of [[1, 420], [2, 500], [3, 580]]) f.party(x, ya, String(i), { r: 18, corrupt: i === 3 });
  f.text(500, ya + 52, "no short piece fits its image", { anchor: "middle", size: 15, weight: 600, tone: "secret" });

  const y0 = 176; f.line([20, y0], [620, y0], { stroke: "rule", sw: 1 });
  f.head(20, y0 + 26, "Masked: only the sum of the honest values shows");
  const yt = y0 + 84, fallen = [[], [1], [1, 3]], late = [null, [1, 2], [2, 3]], where = [[0, 66], [0, 98], [-62 - 26, 98 - 22]];
  X.forEach((cx, k) => { const P = tri(cx, yt);
    for (const [a, b] of [[1, 2], [1, 3], [2, 3]]) { const shown = fallen[k].includes(a) || fallen[k].includes(b), now = late[k] && late[k][0] === a && late[k][1] === b;
      f.line(P[a], P[b], { stroke: now ? "ink" : shown ? "ink3" : "secret", sw: now ? 4.5 : shown ? 1.6 : 3.5, dash: shown && !now ? "3 4" : undefined, layer: "back" }); }
    for (const i of [1, 2, 3]) f.party(...P[i], String(i), { r: 18, corrupt: fallen[k].includes(i) });
    delta([cx + where[k][0], yt + where[k][1]]);
    f.note(cx, yt + 134, ["all masks hidden", "mask 1\u20132 is set to fit", "mask 2\u20133 is set to fit"][k], { anchor: "middle" });
  });
  f.arrow([186, yt + 40], [246, yt + 40], { label: "corrupt 1" }); f.arrow([394, yt + 40], [454, yt + 40], { label: "corrupt 3" });
  const yl = yt + 172;
  f.line([24, yl], [52, yl], { stroke: "secret", sw: 3.5 }); f.note(60, yl, "hidden mask");
  f.line([166, yl], [194, yl], { stroke: "ink", sw: 4.5 }); f.note(202, yl, "chosen late");
  f.line([312, yl], [340, yl], { stroke: "ink3", sw: 1.6, dash: "3 4" }); f.note(348, yl, "shown");
  delta([440, yl]); f.note(462, yl, "planted value");
});
