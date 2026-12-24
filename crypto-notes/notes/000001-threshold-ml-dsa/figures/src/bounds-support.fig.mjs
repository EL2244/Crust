import { figure } from "./kit.mjs";

// A fixed pseudo-random sequence, so that the figure is the same at each build.
let seed = 0;
const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
const gauss = () => Math.sqrt(-2 * Math.log(rnd() + 1e-9)) * Math.cos(2 * Math.PI * rnd());

export default figure({ alt: "Four designs against the box that a standard signer fills evenly. Secret tests fill the same box and a public filter fills a slightly smaller one. A flat circuit spills over the edge at times, and a Gaussian response crowds the inner half of its range." }, (f) => {
  seed = 20261;
  const W = 295, H = 262, X = 20, gap = 10, bw = 196, bh = 92, band = 26;
  const cell = (i, family, name, verdict, ok, points, opts = {}) => {
    const x = X + (i % 2) * (W + gap), y = 16 + Math.floor(i / 2) * (H + gap), cx = x + W / 2 + 10, cy = y + 124;
    f.panel(x, y, W, H);
    f.chip(x + 14, y + 26, name, family, { anchor: "start", soft: opts.soft });
    // What the verifier accepts, and inside it the box of the standard signer.
    for (const s of [-1, 1]) f.rect(cx - bw / 2, s < 0 ? cy - bh / 2 - band : cy + bh / 2, bw, band, { fill: f.hatch(), r: 0, opacity: 0.35 });
    f.rect(cx - bw / 2, cy - bh / 2 - band, bw, bh + 2 * band, { stroke: "ink3", dash: "4 3", r: 0 });
    f.rect(cx - bw / 2, cy - bh / 2, bw, bh, { fill: "bg", stroke: "stock", sw: 2, r: 0 });
    if (opts.inner) f.rect(cx - bw / 2 * opts.inner, cy - bh / 2 * opts.inner, bw * opts.inner, bh * opts.inner, { stroke: family, dash: "2 3", sw: 1.2, r: 0 });
    if (opts.half) for (const s of [-1, 1]) f.line([cx + s * bw / 4, cy - bh / 2], [cx + s * bw / 4, cy + bh / 2], { stroke: "ink", dash: "3 3", sw: 1.4 });
    points.forEach(([a, b]) => { const out = Math.abs(b) > 1, px = cx + a * (bw / 2 - 4), py = cy + b * (bh / 2 - (out ? -3 : 4));
      if (out) { f.circle(px, py, 6, { fill: "bg", stroke: "ink", sw: 1.6, layer: "top" }); f.circle(px, py, 2.6, { fill: "ink", layer: "top" }); }
      else f.circle(px, py, 2.5, { fill: family, opacity: 0.85 }); });
    f.text(cx - bw / 2 - 12, cy, "$\\mathbf{r}_0$", { anchor: "end", size: 15, color: "ink2" });
    f.text(cx, cy + bh / 2 + band + 13, "$\\mathbf{z}$", { anchor: "middle", size: 15, color: "ink2" });
    const ty = y + H - 24, mx = x + 24;
    if (ok) f.poly([[mx - 7, ty], [mx - 2, ty + 6], [mx + 8, ty - 7]], { open: true, stroke: "public", sw: 2.6 });
    else for (const s of [1, -1]) f.line([mx - 6, ty - 6 * s], [mx + 6, ty + 6 * s], { stroke: "ink", sw: 2.6 });
    f.text(mx + 18, ty, verdict, { size: 15 });
  };
  const even = (k, s) => Array.from({ length: k }, (_, j) => [s * (2 * (((j % 10) + rnd()) / 10) - 1), s * (2 * ((Math.floor(j / 10) + rnd()) / (k / 10)) - 1)]);
  cell(0, "moulin", "secret tests", "the same box", true, even(50, 1), { soft: true });
  cell(1, "gyre", "public filter", "inside it, at distance 0.58", true, even(50, 0.8), { inner: 0.84 });
  cell(2, "gyre", "flat circuit", "near it, at times outside", false, [...even(50, 1), [-0.55, -1.22], [0.62, 1.25]], { soft: true });
  cell(3, "moulin", "Gaussian response", "crowds the inner half", false, Array.from({ length: 56 }, (_, j) => [0.2365 * gauss(), 2 * ((j + rnd()) / 56) - 1]), { half: true });
  const ly = 16 + 2 * (H + gap) + 8;
  f.rect(X + 4, ly, 22, 14, { fill: "bg", stroke: "stock", sw: 2, r: 0 });
  f.text(X + 34, ly + 7, "standard signer, evenly", { size: 15, color: "ink2" });
  f.rect(X + 244, ly, 22, 14, { fill: f.hatch(), stroke: "ink3", dash: "4 3", r: 0, opacity: 0.6 });
  f.text(X + 274, ly + 7, "valid, but never signed", { size: 15, color: "ink2" });
});
