import fs from "node:fs";
import { figure, SIZE } from "./kit.mjs";
const D = JSON.parse(fs.readFileSync(new URL("./data/designs.json", import.meta.url))), by = D.designs, num = (v) => Math.round(v).toLocaleString("en-US");
const each = (k) => by[k].reads.value / by[k].signers, far = (k) => [by[k].rung.core, by[k].rung.machinery].sort().pop(), note = (k) => "for " + num(by[k].signers) + ": rung " + far(k);

// Bytes that a verifier reads for each signer.
const ROWS = [["plain list", each("plain-list"), "list"], ["bound", D.bounds.aggregate, null, "about "], ["flat Moraine", each("moraine-flat"), "aggregate"], ["two-layer", each("moraine-two-layer"), "aggregate"]].map((r) => [...r.slice(0, 3), (r[3] ?? "") + num(r[1])]);
export default figure({ alt: "Top: bytes that a verifier reads for each signer, on a log scale: 3,309 in a list, about 767 while SHAKE is a black box, 137 in one flat proof and 7 in a two-layer proof. Bottom: signatures go into inner proofs that each state a digest, and one short outer proof verifies them. The reduction extracts the digests from the outer proof and decodes one signature from a digest by a trapdoor." }, (f) => {
  const l = 176, r = 524, px = (v) => l + (r - l) * Math.log10(v) / 3.6;
  f.panel(12, 12, 616, 226); f.text(28, 36, "**Bytes that the verifier reads for each signer,** on a log scale");
  for (const e of [0, 1, 2, 3]) { f.line([px(10 ** e), 56], [px(10 ** e), 202], { stroke: "rule", sw: 1 }); f.text(px(10 ** e), 218, ["1", "10", "100", "1,000", "10,000"][e], { size: SIZE.min, color: "ink2", anchor: "middle" }); }
  ROWS.forEach(([s, v, fam, lab], i) => { const y = 74 + i * 37;
    if (fam) { f.chip(28, y, s, fam, { anchor: "start" }); f.rect(l, y - 8, px(v) - l, 16, { fill: fam, r: 2, opacity: 0.85 }); }
    else { f.text(40, y, "black-box hash", { size: SIZE.small, weight: 600 }); f.rect(l, y - 8, px(v) - l, 16, { fill: f.hatch(), stroke: "ink", sw: 1.2, r: 2 }); }
    const t = f.text(px(v) + 8, y, lab, { size: SIZE.small, weight: 600, halo: "panel" });
    const n = ["", "a bound", note("moraine-flat") + ", classically", note("moraine-two-layer")][i]; if (n) f.text(t.r + 8, y, n, { size: SIZE.min, color: "ink2", halo: "panel" }); });

  const Y = 250, xs = [74, 178, 282, 386], star = 3, rail = 452, nx = 468, shift = (i) => (i === star ? -14 : 0);
  f.panel(12, Y, 616, 344); f.text(28, Y + 24, "Two layers, and the reduction's way back", { weight: 600 });
  let victim;
  xs.forEach((x, i) => { for (let k = 0; k < 6; k++) { const mine = i === star && k === 4, t = f.tone(mine ? "public" : "stock");
    const b = f.rect(x - 43 + k * 15, Y + 48, 11, 34, { fill: mine ? t.line : t.fill, stroke: t.line, sw: 1.2, r: 2 }); if (mine) victim = b; } });
  const side = (y, s) => f.note(nx, y, s, { width: 150, size: SIZE.min });
  side(Y + 65, "standard signatures");
  const inner = xs.map((x) => f.step(x, Y + 142, "**inner** proof", { w: 88, h: 48, size: 15, tone: "stock" }));
  const dig = xs.map((x, i) => f.value(x, Y + 198, "$\\mathsf{D}_" + (i + 1) + "$", "encrypted", { size: 16 }));
  xs.forEach((x, i) => { f.arrow([x + shift(i), Y + 85], [x + shift(i), inner[i].t]); f.line([x, inner[i].b], [x, dig[i].t], { stroke: "ink3" }); });
  side(Y + 151, "sound, longer than the outer proof, with SHAKE inside"); side(Y + 200, "each states a digest");
  const outer = f.step(230, Y + 298, "**outer** proof, " + num(by["moraine-two-layer"].reads.value / 1000) + " kB: the inner proofs verify", { w: 400, h: 44, size: 15, tone: "stock" });
  xs.forEach((x, i) => f.arrow([x + shift(i), dig[i].b], [x + shift(i), outer.t]));
  side(Y + 298, "the aggregate");
  const o = { tone: "public", sw: 2.25, dash: true }, w = { size: 15, weight: 600, tone: "public" };
  f.arrow([xs[star] + 14, outer.t], [xs[star] + 14, dig[star].b], o); f.text(xs[star] + 26, Y + 248, "1  extract: oracle queries", w);
  f.arrow(dig[star].right, victim.bottom, { ...o, via: [[rail, dig[star].cy], [rail, Y + 104], [victim.cx, Y + 104]] });
  f.text(nx, Y + 104, "2  decode: trapdoor", w);
});
