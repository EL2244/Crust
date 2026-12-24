import { figure } from "./kit.mjs";

// Each signature confines t0 to a slab. A slab whose edge passes through t0 is tight.
export default figure({ alt: "Each signature confines the low part of the key to a slab. With few signatures the slabs meet in a polygon. Once the slabs whose edge passes through the true point surround it, only that point is left." }, (f) => {
  // One coefficient.
  const y0 = 62, x0 = 60, x1 = 580, u = 350, B = 190;
  f.head(20, 20, "One coefficient of one signature");
  f.rect(u - B, y0 - 11, 2 * B, 22, { fill: f.tone("public").fill, r: 3, layer: "back" });
  f.line([x0, y0], [x1, y0], { stroke: "ink3" });
  for (const x of [u - B, u + B]) f.line([x, y0 - 15], [x, y0 + 15], { stroke: "public", sw: 2.2 });
  f.circle(u, y0, 5, { fill: "bg", stroke: "public", sw: 2, layer: "top" });
  f.text(u, y0 + 20, "$u$", { anchor: "middle", v: "top" });
  f.text(u - B, y0 + 20, "$u - B$", { anchor: "middle", v: "top" });
  f.text(u + B, y0 + 20, "$u + B$", { anchor: "middle", v: "top" });
  const s = u - 112; f.circle(s, y0, 5.5, { fill: "secret", layer: "top" });
  f.text(s, y0 + 20, "$(c\\,\\mathbf{t}_0)_j$", { anchor: "middle", v: "top", tone: "secret" });

  // Two panels in the plane.
  const top = 132, W = 290, H = 250;
  const clip = (poly, a, b) => { const out = [];   // keeps a . p <= b
    for (let i = 0; i < poly.length; i++) { const p = poly[i], q = poly[(i + 1) % poly.length], dp = a[0] * p[0] + a[1] * p[1] - b, dq = a[0] * q[0] + a[1] * q[1] - b;
      if (dp <= 0) out.push(p);
      if ((dp < 0 && dq > 0) || (dp > 0 && dq < 0)) { const t = dp / (dp - dq); out.push([p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])]); } }
    return out; };
  const panel = (px, title, cuts) => {
    f.panel(px, top + 26, W, H); f.head(px, top + 6, title);
    const c = [px + W / 2, top + 26 + H / 2], frame = [[px + 8, top + 34], [px + W - 8, top + 34], [px + W - 8, top + 18 + H], [px + 8, top + 18 + H]];
    let poly = frame;
    for (const [deg, d] of cuts) { const a = [Math.cos(deg * Math.PI / 180), Math.sin(deg * Math.PI / 180)]; poly = clip(poly, a, a[0] * c[0] + a[1] * c[1] + d); }
    if (poly.length > 2) f.poly(poly, { fill: f.tone("public").fill, stroke: "public", sw: 1.2 });
    for (const [deg, d] of cuts) { const a = [Math.cos(deg * Math.PI / 180), Math.sin(deg * Math.PI / 180)], b = a[0] * c[0] + a[1] * c[1] + d;
      const seg = clip(clip(frame, a, b + 0.01), [-a[0], -a[1]], -(b - 0.01)); if (seg.length < 2) continue;
      let p = seg[0], q = seg[0], best = 0; for (const m of seg) for (const k of seg) { const L = Math.hypot(m[0] - k[0], m[1] - k[1]); if (L > best) { best = L; p = m; q = k; } }
      f.line(p, q, d === 0 ? { stroke: "ink", sw: 2 } : { stroke: "ink3", sw: 1, dash: "4 3" });
      if (d === 0) { const m = [c[0] + 0.62 * (q[0] - c[0]), c[1] + 0.62 * (q[1] - c[1])]; f.arrow(m, [m[0] - 22 * a[0], m[1] - 22 * a[1]], { color: "ink", gap: 0, sw: 1.4 }); } }
    f.circle(c[0], c[1], 5.5, { fill: "secret", layer: "top" });
    return c;
  };
  const loose = [[10, 70], [75, 52], [140, 84], [200, 60], [262, 74], [318, 58]];
  const a = panel(20, "Few signatures: a polygon", loose);
  f.text(a[0] + 10, a[1] - 2, "$\\mathbf{t}_0$", { tone: "secret" });
  const b = panel(330, "Tight edges on all sides: a point", [...loose, [30, 0], [155, 0], [275, 0]]);
  f.text(b[0] + 26, b[1] - 30, "$\\mathbf{t}_0$", { tone: "secret" });
  f.note(20, top + H + 44, "Dashed: the edge of a slab. Solid: a tight edge, where $r_0 = \\pm B$, with the side that it allows.", { width: 600, v: "top" });
});
