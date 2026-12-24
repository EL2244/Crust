import fs from "node:fs";
import { figure } from "./kit.mjs";
const D = JSON.parse(fs.readFileSync(new URL("./data/designs.json", import.meta.url))), lg = (k) => Math.log2(D.life[k].value), fresh = Math.round(Math.log2(D.bounds.leakFresh));

export default figure({ alt: "A scale of signatures for one key with the budgets of Nilas and TALUS, and the counts two to the 23 and two to the 30. A capped key whose counter is restored from a backup passes its budget. Short-lived keys each stay under it, and the signers or a root key certify each." }, (f) => {
  // The scale, in powers of two.
  const x = 30, w = 580, y = 112, px = (e) => x + w * (e - 8) / 26;
  f.head(20, 22, "signatures under one key, with no rejection");
  f.rect(px(fresh), y - 9, px(30) - px(fresh), 18, { fill: f.tone("budget").fill, r: 0 }); f.rect(px(30), y - 9, x + w - px(30), 18, { fill: f.hatch(), r: 0 });
  f.arrow([x, y], [x + w, y], { gap: 0, color: "ink2" });
  for (const e of [10, 15, fresh, 30]) { f.line([px(e), y - 9], [px(e), y + 9], { stroke: "ink", sw: 1.6 }); f.text(px(e), y + 14, "$2^{" + e + "}$", { size: 15, anchor: "middle", v: "top" }); }
  [["nilas", "Nilas", "short", 84], ["talus", "TALUS", "published", 184]].forEach(([k, s, fam, cx]) => { const b = f.chip(cx, y - 48, s, fam);
    f.line([cx, b.b], [px(lg(k)), y], { stroke: "ink3", sw: 1.2, layer: "back" }); f.circle(px(lg(k)), y, 4.5, { fill: k === "nilas" ? "budget" : "bg", stroke: k === "nilas" ? "bg" : "ink2", sw: 1.6, layer: "top" }); });
  f.text(px(fresh), y - 14, "a wider key has lost its lead over\na standard key (estimate)", { size: 15, v: "bottom", tone: "budget", weight: 600 });
  f.text(x + w, y + 38, "past $2^{30}$, an observer rounds to the key", { size: 15, v: "top", weight: 600, anchor: "end" });
  f.note(x - 10, y + 38, "the designs' own budgets", { v: "top" });

  // Leakage against time, drawn by hand.
  const L = 30, R = 610;
  const frame = (top, h, s) => { const base = top + h, cap = base - 62; f.head(20, top, s);
    f.arrow([L, base], [R, base], { gap: 0, color: "ink3" }); f.line([L, cap], [R, cap], { stroke: "ink", sw: 1.6, dash: "6 4" }); return { base, cap }; };
  const A = frame(208, 138, "a capped key, and its counter"), k = 62 / 300, bx = L + 110, rx = L + 270, ex = rx + 190;
  f.poly([[L, A.base], [ex, A.base - k * (ex - L)], [ex, A.base]], { fill: f.tone("budget").fill, sw: 0, layer: "back" });
  f.poly([[L + 300, A.cap], [ex, A.base - k * (ex - L)], [ex, A.cap]], { fill: f.hatch(), sw: 0 });
  f.line([L, A.base], [ex, A.base - k * (ex - L)], { stroke: "budget", sw: 2.8 });
  f.poly([[rx, A.base - k * (rx - L)], [rx, A.base - k * (bx - L)], [ex, A.cap]], { open: true, stroke: "ink", sw: 1.8, dash: "2 4" });
  f.line([bx, A.base - k * (bx - L)], [rx, A.base - k * (bx - L)], { stroke: "ink3", sw: 1 }); f.circle(bx, A.base - k * (bx - L), 4, { fill: "ink" });
  for (const [u, s] of [[bx, "backup"], [rx, "restore"]]) { f.line([u, A.base - 5], [u, A.base + 5], { stroke: "ink", sw: 1.6 }); f.text(u, A.base + 10, s, { size: 15, anchor: "middle", v: "top" }); }
  f.text(ex + 10, A.base - k * (ex - L) + 2, "the true leak", { size: 15, weight: 600, tone: "budget" });
  f.text(ex + 10, A.cap + 22, "the counter", { size: 15 });
  f.note(L, A.cap - 6, "budget", { v: "bottom", color: "ink", weight: 600 }); f.note(R, A.base + 10, "signatures", { anchor: "end", v: "top" });

  const B = frame(414, 160, "short-lived keys: the count dies with the share"), lives = [1, 1, 0.45, 1, 1], tw = 116;
  const root = f.rect(L, 436, R - L, 28, { fill: f.tone("stock").fill, stroke: "stock", sw: 1.3, r: 14 });
  f.text(root.cx, root.cy, "the signers vouch, or a root key certifies", { size: 15, anchor: "middle" });
  let u = L + 8;
  lives.forEach((v) => { const e = u + tw * v, t = B.base - 56 * v;
    f.poly([[u, B.base], [e, t], [e, B.base]], { fill: f.tone("budget").fill, stroke: "budget", sw: 2.2 });
    f.arrow([u + 5, root.b], [u + 5, B.base - 10], { color: "stock", sw: 1.4 });
    if (v < 1) { f.marker(e, t, "classical", { r: 7, color: f.c.ink }); f.text(e, B.base + 10, "restart", { size: 15, anchor: "middle", v: "top" }); }
    u = e + 9; });
  f.note(R, B.cap - 6, "budget", { v: "bottom", color: "ink", weight: 600, anchor: "end" }); f.note(R, B.base + 10, "signatures", { anchor: "end", v: "top" });
});
