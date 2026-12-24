import fs from "node:fs";
import { figure, SIZE } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";

// chain-bytes.json holds the bytes of votes and certificates that one validator sends for one block (commonware/sim/tables.py figure).
const rows = JSON.parse(fs.readFileSync(new URL("./chain-bytes.json", import.meta.url)));
const of = (form) => rows.filter((r) => r.form === form).sort((a, b) => a.n - b.n), N = of("lists").map((r) => r.n);
const forms = [["lists", "whole lists", "list", 2.6], ["announced", "announced lists", "list", 2], ["ed25519", "Ed25519 lists", "classical", 1.5], ["bls", "BLS with its seed", "classical", 1.5]];

export default figure({ alt: "Bytes of votes and certificates that a validator sends for each block against the number of validators, for threshold BLS with its seed, Ed25519 lists, whole lists and announced lists." }, (f) => {
  const p = plot(f, { x: 20, y: 18, w: 468, h: 460, X: { min: 3.6, max: 108, log: true, ticks: N, label: "validators" }, Y: { min: 1e3, max: 1e8, log: true, format: bytes, label: "votes and certificates that a validator sends for a block" },
    lines: [{ points: [[3.6, 1e5], [108, 1e5]], color: "ink", dash: "1 5", sw: 2 },
      ...forms.map(([id, , family, sw]) => ({ points: of(id).map((r) => [r.n, r.bytes]), sw, ...(family === "list" ? { family } : { color: "ink2", dash: id === "bls" ? "4 3" : "2 3" }) }))] });
  const tags = [{ y: p.py(1e5), s: "a block of 100 kB", o: { size: SIZE.min, color: "ink" } }];
  for (const [id, s, family] of forms) { const R = of(id), c = family === "list" ? "stock" : "ink2";
    for (const r of R) f.circle(p.px(r.n), p.py(r.bytes), 4.5, { fill: r.how === "computed" ? "bg" : c, stroke: c, sw: 1.7, layer: "top" });
    tags.push({ y: p.py(R[R.length - 1].bytes), s, o: { size: SIZE.small, weight: 600, tone: family === "list" ? family : undefined, color: "ink2" } }); }
  tags.sort((a, b) => a.y - b.y);
  for (let pass = 0; pass < 20; pass++) tags.slice(1).forEach((t, k) => { const d = 22 - (t.y - tags[k].y); if (d > 0) { t.y += d / 2; tags[k].y -= d / 2; } });
  for (const t of tags) f.text(p.area.r + 8, t.y, t.s, t.o);
  const kinds = new Set(rows.map((r) => r.how === "computed" ? "hollow" : "filled"));
  f.legend(20, p.b + 12, 600, [["filled", "measured"], ["hollow", "computed"]].filter(([k]) => kinds.has(k)));
});
