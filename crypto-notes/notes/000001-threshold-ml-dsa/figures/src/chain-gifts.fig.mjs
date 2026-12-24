import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// A rung of the ladder of assumptions, drawn as on the ladder itself.
const rung = (f, x, y, s) => { f.circle(x, y, 13, { fill: "bg", stroke: "ink", sw: 1.8 }); f.text(x, y, s, { size: SIZE.min, weight: 700, anchor: "middle" }); };

export default figure({ alt: "Three properties of threshold BLS, the features of a chain that use each, and what replaces each feature under ML-DSA." }, (f) => {
  const L = 20, A = 34, B = 226, C = 410, R = 596, H = 158, gap = 12, y0 = 46;
  f.note(A, 24, "threshold BLS has", { weight: 600 }); f.note(B, 24, "the chain gets", { weight: 600 }); f.note(C, 24, "with ML-DSA", { weight: 600 }); f.note(R + 14, 24, "rung", { weight: 600, anchor: "end" });
  const dot = (x, y, o = {}) => f.circle(x, y, o.r ?? 6, { fill: o.fill ?? "bg", stroke: o.stroke ?? "ink2", sw: 1.6, dash: o.dash, layer: "top" });
  const rows = [
    { head: "public combination", feats: ["short\ncertificates"], outs: [["lists of votes", "list", "1"], ["Freshet", "short", "2"], ["flat proof", "aggregate", "1", 1], ["two-layer proof", "aggregate", "4b", 1]],
      draw(y) { const ys = [y + 62, y + 88, y + 114, y + 140].map((v) => v - 4); ys.forEach((v) => { dot(56, v, { fill: f.tone("shared").fill, stroke: "shared" }); f.arrow([64, v], [158, y + 97], { sw: 1.2, gap: 5, tone: "ink3" }); }); dot(170, y + 97, { r: 9, fill: f.tone("public").fill, stroke: "public" }); } },
    { head: "uniqueness", feats: ["seed,\ntimelock"], outs: [["Varve", "seed", "1"], ["leaders in turn", "list", null, 0, "no seed"]],
      draw(y) { const xs = [52, 78, 104, 130], a = y + 66, b = y + 128;
        xs.forEach((x, i) => { dot(x, a, i < 3 ? { fill: f.tone("shared").fill, stroke: "shared" } : { stroke: "ink3", dash: "2 2" }); dot(x, b, i > 0 ? { fill: f.tone("shared").fill, stroke: "shared" } : { stroke: "ink3", dash: "2 2" }); });
        f.arrow([140, a + 3], [170, y + 90], { sw: 1.4, gap: 2, tone: "ink3" }); f.arrow([140, b - 3], [170, y + 104], { sw: 1.4, gap: 2, tone: "ink3" }); f.marker(180, y + 97, "seed", { r: 9 }); } },
    { head: "linear sharing", feats: ["one key for all\ncommittees"], outs: [["walk over lists", "list", "1"], ["group key", "moulin", null, 1, "the signer's"], ["short-lived keys", "short", "2", 1]],
      draw(y) { const x0 = 52, yc = y + 100, g = (k) => (t) => yc - k * (t * 62 - t * t * 46), P = (k) => Array.from({ length: 31 }, (_, i) => [x0 + i * 4.6, g(k)(i / 30 * 1.25)]);
        f.line([x0, y + 52], [x0, y + 146], { stroke: "ink3", sw: 1 });
        f.poly(P(1.9), { open: true, stroke: "shared", sw: 1.6 }); f.poly(P(-1.9), { open: true, stroke: "shared", sw: 1.6, dash: "4 3" });
        for (const k of [1.9, -1.9]) for (const i of [8, 15, 22, 29]) { const p = P(k)[i]; dot(p[0], p[1], { r: 4.5, fill: f.tone("shared").fill, stroke: "shared" }); }
        dot(x0, yc, { r: 7, fill: f.tone("public").fill, stroke: "public" });
        f.note(128, yc - 16, "old", { size: SIZE.min, anchor: "middle" }); f.note(128, yc + 16, "new", { size: SIZE.min, anchor: "middle" }); } },
  ];
  rows.forEach((r, i) => { const y = y0 + i * (H + gap);
    f.panel(L, y, 600, H); f.text(A, y + 24, r.head, { weight: 600 }); r.draw(y);
    const t = f.text(B, y + H / 2 + 10, r.feats[0]);
    const n = r.outs.length, dy = n > 3 ? 34 : 42, top = y + H / 2 + (n > 3 ? 2 : 10) - (n - 1) * dy / 2;
    r.outs.forEach(([s, fam, k, late, word], j) => { const cy = top + j * dy, c = f.chip(C, cy, s, fam, { anchor: "start" });
      f.arrow([354, y + H / 2 + 10], [C - 2, cy], { sw: 1.4, tone: "ink2", gap: 2, dash: late ? "3 3" : undefined });
      if (k) rung(f, R, cy, k); else f.note(R + 14, cy, word, { anchor: "end", size: SIZE.min }); });
  });
  const y = y0 + 3 * (H + gap) + 10;
  f.arrow([L + 4, y], [L + 40, y], { sw: 1.4, gap: 0 }); f.note(L + 48, y, "as consensus runs");
  f.arrow([L + 224, y], [L + 260, y], { sw: 1.4, gap: 0, dash: "3 3" }); f.note(L + 268, y, "beside consensus, after finality");
});
