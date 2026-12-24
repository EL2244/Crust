import fs from "node:fs";
import { figure } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";
const D = JSON.parse(fs.readFileSync(new URL("./data/rime-frontier.json", import.meta.url)));
const LINE = { 65: { family: "rime", sw: 2.6 }, 87: { family: "rime", sw: 1.8, dash: "1.5 4.5" }, estimates: { family: "rime", sw: 1.8, dash: "7 4" }, published: { color: "ink3", sw: 1.5 } };

export default figure({ alt: "Bytes that one signer sends for a signature, against the size of the group, on a logarithmic scale, for the ML-DSA-65 and ML-DSA-87 verifiers. Every form grows exponentially. From three signers on, accept bits first, share estimates and the larger verifier each lower the curve." }, (f) => {
  const xy = (s) => D.cells.flatMap((c, i) => (s.points[c] ? [[i, ...s.points[c]]] : [])), ours = (s) => s.line !== "published";
  const p = plot(f, { x: 20, y: 14, w: 600, h: 440, left: 58, bottom: 34, X: { min: -0.3, max: D.cells.length - 0.7, ticks: D.cells.map((_, i) => i), format: (i) => D.cells[i], label: "" },
    Y: { min: 1e4, max: 3e6, log: true, format: bytes, label: "bytes sent by one signer for a signature" },
    lines: D.series.map((s) => ({ points: xy(s), ...LINE[s.line] })),
    points: D.series.flatMap((s) => xy(s).map(([x, v, how]) => ({ x, y: v, family: ours(s) ? "rime" : "published", hollow: how !== "measured" }))) });
  for (const s of D.series) { const [at, dx, dy, anchor] = s.place;
    f.text(p.px(D.cells.indexOf(at)) + dx, p.py(s.points[at][0]) + dy, s.label, { size: 15, weight: ours(s) ? 600 : 400, tone: ours(s) ? "rime" : undefined, color: "ink2", anchor, halo: true }); }
  const y = p.b + 14;
  [[24, 65, "ML-DSA-65, rung 2"], [226, 87, "ML-DSA-87, rung 2*"], [434, "estimates", "ML-DSA-65, rung 3"]].forEach(([x, k, s]) => { f.line([x, y + 9], [x + 28, y + 9], { stroke: "rime", sw: LINE[k].sw, dash: LINE[k].dash }); f.note(x + 36, y + 9, s); });
  f.legend(20, y + 26, 600, [["filled", "measured"], ["hollow", "computed or cited"]]);
});
