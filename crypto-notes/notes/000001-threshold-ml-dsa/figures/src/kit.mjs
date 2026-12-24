// A small drawing kit. A figure is a function of a canvas f, and it is drawn once for each theme.
import { layout, Glyphs } from "./type.mjs";
import { THEMES, FAMILIES, SIZE, STROKE, OBSTACLE } from "./theme.mjs";
export { SIZE, STROKE, FAMILIES, OBSTACLE };

export const figure = (meta, draw) => ({ meta, draw });
const n = (x) => +(+x).toFixed(1);
const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/"/g, "&quot;");
const attrs = (o) => Object.entries(o).filter(([, v]) => v !== undefined && v !== null && v !== false)
  .map(([k, v]) => " " + k + '="' + (typeof v === "number" ? n(v) : esc(v)) + '"').join("");

// A box knows its edges, and gives the points at which arrows start and end.
export function box(x, y, w, h) {
  const b = { x, y, w, h, l: x, t: y, r: x + w, b: y + h, cx: x + w / 2, cy: y + h / 2 };
  b.left = [b.l, b.cy]; b.right = [b.r, b.cy]; b.top = [b.cx, b.t]; b.bottom = [b.cx, b.b]; b.center = [b.cx, b.cy];
  b.at = (fx, fy) => [x + w * fx, y + h * fy];
  return b;
}

export class Canvas {
  constructor(meta, themeName) {
    this.meta = meta; this.theme = themeName; this.c = THEMES[themeName]; this.w = meta.w || 640; this.pad = meta.pad ?? 20;
    this.G = new Glyphs(); this.layers = { back: [], mid: [], top: [] }; this.labels = []; this.extent = []; this.hatched = false;
  }
  tone(t) { const v = this.c[FAMILIES[t]?.tone || t]; if (!v || !v.line) throw new Error("unknown tone " + t); return v; }
  col(x) { return x === undefined || x === "none" ? x : typeof this.c[x] === "string" ? this.c[x] : x.startsWith("#") || x.startsWith("url") ? x : this.tone(x).line; }
  put(s, layer = "mid", b) { this.layers[layer].push(s); if (b) this.extent.push(b); }
  measure(s, o) { return layout(s, o); }

  // ---- primitives -------------------------------------------------------------------------------
  rect(x, y, w, h, o = {}) {
    const b = box(x, y, w, h);
    this.put("<rect" + attrs({ x, y, width: w, height: h, rx: o.r ?? 6, fill: this.col(o.fill) ?? "none", stroke: this.col(o.stroke),
      "stroke-width": o.stroke ? o.sw ?? STROKE.line : undefined, "stroke-dasharray": o.dash, opacity: o.opacity }) + "/>", o.layer, b);
    return b;
  }
  circle(cx, cy, r, o = {}) {
    const b = box(cx - r, cy - r, 2 * r, 2 * r);
    this.put("<circle" + attrs({ cx, cy, r, fill: this.col(o.fill) ?? "none", stroke: this.col(o.stroke),
      "stroke-width": o.stroke ? o.sw ?? STROKE.line : undefined, "stroke-dasharray": o.dash, opacity: o.opacity }) + "/>", o.layer, b);
    return b;
  }
  path(d, o = {}) {
    this.put("<path" + attrs({ d, fill: this.col(o.fill) ?? "none", stroke: this.col(o.stroke ?? (o.fill ? undefined : "ink2")),
      "stroke-width": o.sw ?? STROKE.line, "stroke-dasharray": o.dash, "stroke-linecap": o.cap ?? "round", "stroke-linejoin": "round", opacity: o.opacity }) + "/>", o.layer);
  }
  line(a, b, o = {}) { this.path("M" + n(a[0]) + " " + n(a[1]) + "L" + n(b[0]) + " " + n(b[1]), o); this.extent.push(box(Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.abs(a[0] - b[0]), Math.abs(a[1] - b[1]))); }
  poly(pts, o = {}) { this.path("M" + pts.map((p) => n(p[0]) + " " + n(p[1])).join("L") + (o.open ? "" : "Z"), o); }

  // Text. x is the left edge, middle or right edge by anchor; y is the top, middle, first baseline or bottom by v.
  text(x, y, s, o = {}) {
    const size = o.size ?? SIZE.label, L = layout(s, { size, weight: o.weight ?? 400, width: o.width, leading: o.leading });
    const anchor = o.anchor ?? "start", v = o.v ?? "middle";
    const left = anchor === "middle" ? x - L.w / 2 : anchor === "end" ? x - L.w : x;
    const top = v === "top" ? y : v === "bottom" ? y - L.h : v === "base" ? y - L.lines[0].base : y - L.mid;
    const b = box(left, top, L.w, L.h), color = o.tone ? this.tone(o.tone).text : this.col(o.color ?? "ink");
    if (o.halo) this.rect(b.x - 4, b.y - 2, b.w + 8, b.h + 4, { fill: o.halo === true ? "bg" : o.halo, r: 4 });
    let g = L.draw(left, top, color, o.align ?? anchor, this.G);
    if (o.rotate) {
      g = '<g transform="rotate(' + o.rotate + " " + n(x) + " " + n(y) + ')">' + g + "</g>";
      const r = box(x - L.h / 2, y - L.w / 2, L.h, L.w); this.put(g, "top", r); this.labels.push({ s, b: r, size }); return r;
    }
    this.put(g, "top", b); this.labels.push({ s, b, size });
    return b;
  }
  title(s, sub) {
    const t = this.text(this.pad, this.pad, s, { size: SIZE.title, weight: 600, v: "top", width: this.w - 2 * this.pad });
    return sub ? this.text(this.pad, t.b + 6, sub, { size: SIZE.small, color: "ink2", v: "top", width: this.w - 2 * this.pad }) : t;
  }
  head(x, y, s, o = {}) { return this.text(x, y, s, { size: SIZE.head, weight: 600, ...o }); }
  note(x, y, s, o = {}) { return this.text(x, y, s, { size: SIZE.small, color: "ink2", ...o }); }
  panel(x, y, w, h, o = {}) { return this.rect(x, y, w, h, { fill: o.tone ? this.tone(o.tone).fill : "panel", r: 10, layer: "back", ...o, ...(o.tone ? { fill: this.tone(o.tone).fill } : {}) }); }

  // Arrows. via is a list of corner points, bend bows a two-point arrow, and label sits at its middle.
  arrow(a, b, o = {}) {
    const color = o.tone ?? o.color ?? "ink2", sw = o.sw ?? STROKE.line, gap = o.gap ?? 3, hl = 6 + 2 * sw, pts = [a, ...(o.via || []), b];
    const toward = (p, q, d) => { const L = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1; return [p[0] + (q[0] - p[0]) * d / L, p[1] + (q[1] - p[1]) * d / L]; };
    let ctl = null;
    if (o.bend) { const mx = (a[0] + b[0]) / 2, my = (a[1] + b[1]) / 2; ctl = [mx - (b[1] - a[1]) * o.bend, my + (b[0] - a[0]) * o.bend]; }
    const head = (tip, from) => { const base = toward(tip, from, hl), ux = (tip[0] - base[0]) / hl, uy = (tip[1] - base[1]) / hl, s = hl * 0.42;
      this.poly([tip, [base[0] - uy * s, base[1] + ux * s], [base[0] + uy * s, base[1] - ux * s]], { fill: color, stroke: color, sw: 0.8, layer: o.layer }); };
    const first = ctl || pts[1], last = ctl || pts[pts.length - 2];
    const s0 = toward(a, first, gap), tip = toward(b, last, gap), s = o.both ? toward(s0, first, hl - 1) : s0, e = o.head === false ? tip : toward(tip, last, hl - 1);
    let d = "M" + n(s[0]) + " " + n(s[1]);
    if (ctl) d += "Q" + n(ctl[0]) + " " + n(ctl[1]) + " " + n(e[0]) + " " + n(e[1]);
    else {
      for (let i = 1; i < pts.length - 1; i++) { const r = Math.min(o.r ?? 10, Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]) / 2, Math.hypot(pts[i][0] - pts[i + 1][0], pts[i][1] - pts[i + 1][1]) / 2);
        const p = toward(pts[i], pts[i - 1], r), q = toward(pts[i], pts[i + 1], r);
        d += "L" + n(p[0]) + " " + n(p[1]) + "Q" + n(pts[i][0]) + " " + n(pts[i][1]) + " " + n(q[0]) + " " + n(q[1]); }
      d += "L" + n(e[0]) + " " + n(e[1]);
    }
    this.path(d, { stroke: color, sw, dash: o.dash === true ? "5 4" : o.dash, layer: o.layer });
    if (o.head !== false) head(tip, last);
    if (o.both) head(s0, first);
    pts.forEach((p) => this.extent.push(box(p[0], p[1], 0, 0)));
    if (o.label) {
      const k = Math.floor((pts.length - 1) / 2), p = ctl ? [(a[0] + 2 * ctl[0] + b[0]) / 4, (a[1] + 2 * ctl[1] + b[1]) / 4] : o.via?.length % 2 ? pts[k + (pts.length % 2 ? 0 : 1)] : [(pts[k][0] + pts[k + 1][0]) / 2, (pts[k][1] + pts[k + 1][1]) / 2];
      const side = o.side ?? (Math.abs(b[0] - a[0]) >= Math.abs(b[1] - a[1]) ? "above" : "right"), base = { size: o.size ?? SIZE.small, color: o.labelColor ?? "ink", tone: o.labelTone, width: o.width };
      if (side === "above") this.text(p[0], p[1] - 5, o.label, { ...base, anchor: "middle", v: "bottom" });
      else if (side === "below") this.text(p[0], p[1] + 6, o.label, { ...base, anchor: "middle", v: "top" });
      else if (side === "left") this.text(p[0] - 8, p[1], o.label, { ...base, anchor: "end" });
      else if (side === "on") this.text(p[0], p[1], o.label, { ...base, anchor: "middle", halo: o.halo ?? true });
      else this.text(p[0] + 8, p[1], o.label, { ...base });
    }
  }
  brace(a, b, s, o = {}) {
    const horiz = Math.abs(b[0] - a[0]) > Math.abs(b[1] - a[1]), k = (o.flip ? -1 : 1) * 8, color = o.tone ?? "ink3";
    if (horiz) { const m = (a[0] + b[0]) / 2, y = a[1];
      this.path("M" + [a[0], y] + "q0 " + k + " 8 " + k + "H" + n(m - 8) + "q8 0 8 " + k + "q0 " + -k + " 8 " + -k + "H" + n(b[0] - 8) + "q8 0 8 " + -k, { stroke: color });
      return s && this.text(m, y + 2 * k + (k > 0 ? 5 : -5), s, { size: SIZE.small, color: "ink2", tone: o.tone, anchor: "middle", v: k > 0 ? "top" : "bottom", width: o.width }); }
    const m = (a[1] + b[1]) / 2, x = a[0];
    this.path("M" + [x, a[1]] + "q" + k + " 0 " + k + " 8V" + n(m - 8) + "q0 8 " + k + " 8q" + -k + " 0 " + -k + " 8V" + n(b[1] - 8) + "q0 8 " + -k + " 8", { stroke: color });
    return s && this.text(x + 2 * k + (k > 0 ? 6 : -6), m, s, { size: SIZE.small, color: "ink2", tone: o.tone, anchor: k > 0 ? "start" : "end", width: o.width });
  }

  // ---- signs ------------------------------------------------------------------------------------
  // The sign of a role: a dot (one party's secret), a cut disc (shared), a padlock (encrypted), a ring (public).
  sign(cx, cy, role, r = 5.5) {
    const c = this.tone(role).line, o = { layer: "top" };
    if (role === "secret") this.circle(cx, cy, r, { fill: c, ...o });
    else if (role === "shared") for (let i = 0; i < 3; i++) { const a = -Math.PI / 2 + i * 2 * Math.PI / 3, b = a + 2 * Math.PI / 3, m = (a + b) / 2, x = cx + 1.5 * Math.cos(m), y = cy + 1.5 * Math.sin(m), R = r;
      this.path("M" + n(x) + " " + n(y) + "L" + n(x + R * Math.cos(a)) + " " + n(y + R * Math.sin(a)) + "A" + R + " " + R + " 0 0 1 " + n(x + R * Math.cos(b)) + " " + n(y + R * Math.sin(b)) + "Z", { fill: c, sw: 0, ...o }); }
    else if (role === "encrypted") { this.rect(cx - r, cy - r * 0.15, 2 * r, r * 1.35, { fill: c, r: 1.6, ...o }); this.path("M" + n(cx - r * 0.6) + " " + n(cy - r * 0.1) + "v" + n(-r * 0.45) + "a" + n(r * 0.6) + " " + n(r * 0.6) + " 0 0 1 " + n(r * 1.2) + " 0v" + n(r * 0.45), { stroke: c, sw: 1.7, ...o }); }
    else this.circle(cx, cy, r - 0.9, { stroke: c, sw: 1.9, ...o });
  }
  marker(cx, cy, family, o = {}) {
    const r = o.r ?? 6, m = FAMILIES[family].marker, neutral = FAMILIES[family].tone === "plain", c = o.color ?? (neutral ? this.c.ink2 : this.tone(family).line);
    const fill = o.hollow ? { fill: o.under ?? "bg", stroke: c, sw: 1.9, layer: "top" } : { fill: c, stroke: o.edge ?? c, sw: o.edge ? 1.2 : 0.8, layer: "top" };
    const ngon = (k, R, a0) => Array.from({ length: k }, (_, i) => [cx + R * Math.cos(a0 + i * 2 * Math.PI / k), cy + R * Math.sin(a0 + i * 2 * Math.PI / k)]);
    if (m === "circle") this.circle(cx, cy, r, fill);
    else if (m === "square") this.rect(cx - r * 0.88, cy - r * 0.88, r * 1.76, r * 1.76, { ...fill, r: 1.5 });
    else if (m === "diamond") this.poly(ngon(4, r * 1.22, 0), fill);
    else if (m === "triangle") this.poly(ngon(3, r * 1.25, -Math.PI / 2).map((p) => [p[0], p[1] + r * 0.22]), fill);
    else if (m === "down") this.poly(ngon(3, r * 1.25, Math.PI / 2).map((p) => [p[0], p[1] - r * 0.22]), fill);
    else if (m === "hexagon") this.poly(ngon(6, r * 1.08, 0), fill);
    else if (m === "star") this.poly(Array.from({ length: 10 }, (_, i) => { const R = i % 2 ? r * 0.55 : r * 1.25, a = -Math.PI / 2 + i * Math.PI / 5; return [cx + R * Math.cos(a), cy + R * Math.sin(a)]; }), fill);
    else if (m === "bars") for (const d of [-0.72, 0, 0.72]) this.line([cx - r * 0.9, cy + d * r], [cx + r * 0.9, cy + d * r], { stroke: c, sw: 2.1, layer: "top" });
    else if (m === "ring") this.circle(cx, cy, r * 0.85, { fill: o.under ?? "bg", stroke: c, sw: 1.9, layer: "top" });
    else if (m === "cross") for (const s of [1, -1]) this.line([cx - r * 0.75, cy - s * r * 0.75], [cx + r * 0.75, cy + s * r * 0.75], { stroke: c, sw: 2.1, layer: "top" });
    else if (m === "slash") { this.circle(cx, cy, r * 0.85, { stroke: c, sw: 1.6, layer: "top" }); this.line([cx - r * 0.6, cy + r * 0.6], [cx + r * 0.6, cy - r * 0.6], { stroke: c, sw: 1.6, layer: "top" }); }
    else this.circle(cx, cy, r * 0.85, { stroke: c, sw: 1.6, dash: "2.2 2.2", layer: "top" });
  }
  // A numbered dark disc marks an obstacle. One number means one obstacle in all figures.
  badge(cx, cy, k, o = {}) {
    const r = o.r ?? 11;
    this.circle(cx, cy, r + 2, { fill: o.under ?? "bg", layer: "top" }); const b = this.circle(cx, cy, r, { fill: "ink", layer: "top" });
    this.text(cx, cy, String(k), { size: r * 1.3, weight: 700, anchor: "middle", color: "bg" });
    this.labels[this.labels.length - 1].free = true;
    return b;
  }

  // ---- parts. Each takes its middle (cx, cy), sizes itself to its label and returns its box. -------
  sized(cx, cy, s, o, padX, padY, extra = 0) {
    const size = o.size ?? SIZE.label, L = layout(s, { size, weight: o.weight ?? 400, width: o.w ? o.w - 2 * padX - extra : o.width });
    const w = o.w ?? L.w + 2 * padX + extra, h = o.h ?? Math.max(L.h + 2 * padY, size * 2.1), x = o.anchor === "start" ? cx : o.anchor === "end" ? cx - w : cx - w / 2;
    return { L, size, b: box(x, cy - h / 2, w, h) };
  }
  value(cx, cy, s, role = "public", o = {}) {
    const t = this.tone(role), sign = o.sign !== false && ["secret", "shared", "encrypted", "public"].includes(role), extra = sign ? 18 : 0, { b, L, size } = this.sized(cx, cy, s, o, 11, 7, extra);
    if (role === "shared" && o.stack !== false) for (const d of [6, 3]) this.rect(b.x + d, b.y - d, b.w, b.h, { fill: t.fill, stroke: t.line, sw: 1, r: 7 });
    this.rect(b.x, b.y, b.w, b.h, { fill: t.fill, stroke: t.line, sw: o.sw ?? 1.3, r: 7, dash: o.dash });
    const x0 = b.cx - (L.w + extra) / 2;
    if (sign) this.sign(x0 + 5.5, b.cy, role);
    this.text(x0 + extra + L.w / 2, b.cy, s, { size, anchor: "middle", color: "ink", width: o.w ? o.w - 22 - extra : o.width, weight: o.weight });
    return b;
  }
  // A step of a protocol. Give hard a number to mark it as nonlinear, with the obstacle's badge.
  step(cx, cy, s, o = {}) {
    const t = this.tone(o.tone ?? "plain"), { b, size } = this.sized(cx, cy, s, o, 14, 9);
    this.rect(b.x, b.y, b.w, b.h, { fill: o.tone ? t.fill : o.hard ? this.c.obstacle.fill : "bg", stroke: o.hard ? "ink" : o.tone ? t.line : "ink3", sw: o.hard ? STROKE.bold : 1.3, r: 4, dash: o.dash });
    this.text(b.cx, b.cy, s, { size, anchor: "middle", width: o.w ? o.w - 28 : o.width, weight: o.weight });
    if (o.hard && o.hard !== true) this.badge(o.badge === "left" ? b.l : b.r, o.badge === "side" ? b.cy : b.t, o.hard);
    return b;
  }
  gate(cx, cy, s, o = {}) {
    const t = this.tone(o.tone ?? "plain"), { b, size } = this.sized(cx, cy, s, o, 26, 9), k = Math.min(18, b.h / 2);
    this.poly([[b.l, b.cy], [b.l + k, b.t], [b.r - k, b.t], [b.r, b.cy], [b.r - k, b.b], [b.l + k, b.b]], { fill: o.tone ? t.fill : o.hard ? this.c.obstacle.fill : "bg", stroke: o.hard ? "ink" : o.tone ? t.line : "ink2", sw: o.hard ? STROKE.bold : 1.3 });
    this.extent.push(b);
    this.text(b.cx, b.cy, s, { size, anchor: "middle", width: o.w ? o.w - 52 : o.width });
    if (o.hard && o.hard !== true) this.badge(b.r - k / 2 - 2, b.t, o.hard);
    return b;
  }
  hatch() { this.hatched = true; return "url(#hatch)"; }
  obstacle(cx, cy, s, k, o = {}) {
    const { b, size } = this.sized(cx, cy, s, { weight: 600, ...o }, 16, 10, 14);
    this.rect(b.x, b.y, b.w, b.h, { fill: this.c.obstacle.fill, r: 4 }); this.rect(b.x, b.y, 14, b.h, { fill: this.hatch(), r: 0 });
    this.rect(b.x, b.y, b.w, b.h, { stroke: "ink", sw: STROKE.line, r: 4 });
    this.text(b.cx + 7, b.cy, s, { size, weight: o.weight ?? 600, anchor: "middle", width: o.w ? o.w - 46 : o.width });
    if (k) this.badge(b.r, b.t, k);
    return b;
  }
  party(cx, cy, s, o = {}) {
    const r = o.r ?? 17, c = o.corrupt ? "ink" : "ink2";
    const b = box(cx - r, cy - r, 2 * r, 2 * r);
    if (o.corrupt) { this.extent.push(b); this.poly(Array.from({ length: 24 }, (_, i) => { const R = i % 2 ? r * 0.88 : r * 1.14, a = i * Math.PI / 12; return [cx + R * Math.cos(a), cy + R * Math.sin(a)]; }), { fill: this.c.obstacle.fill, stroke: c, sw: 1.6 }); }
    else this.circle(cx, cy, r, { fill: o.tone ? this.tone(o.tone).fill : "panel", stroke: o.tone ?? c, dash: o.idle ? "3 3" : undefined });
    if (s) this.text(cx, cy, s, { size: o.size ?? SIZE.small, anchor: "middle", weight: 500, color: o.idle ? "ink2" : "ink" });
    if (o.label) this.text(cx, cy + r + 5, o.label, { size: SIZE.small, anchor: "middle", v: "top", color: "ink2", width: o.width });
    return b;
  }
  coordinator(cx, cy, s = "coordinator", o = {}) {
    const { b, size } = this.sized(cx, cy, s, { size: SIZE.small, weight: 500, ...o }, 12, 8);
    this.rect(b.x, b.y, b.w, b.h, { fill: "bg", stroke: "ink2", dash: "4 3", r: 4 });
    this.text(b.cx, b.cy, s, { size, weight: 500, anchor: "middle" });
    return b;
  }
  // A design. Ours are filled in the family's hue; published ones are outlined; classical ones are dashed.
  chip(cx, cy, s, family, o = {}) {
    const F = FAMILIES[family], ours = F.tone !== "plain", t = this.tone(family), size = o.size ?? SIZE.small, weight = ours ? 600 : 500;
    const { b, L } = this.sized(cx, cy, s, { ...o, size, weight, h: o.h ?? size * 1.95 }, 11, 4, 17), soft = o.soft;
    if (ours) this.rect(b.x, b.y, b.w, b.h, { fill: soft ? t.fill : t.line, stroke: t.line, sw: 1.3, r: b.h / 2, dash: o.dash });
    else this.rect(b.x, b.y, b.w, b.h, { fill: "bg", stroke: family === "published" ? "ink2" : "ink3", sw: 1.3, r: b.h / 2, dash: family === "published" ? o.dash : "4 3" });
    const x0 = b.cx - (L.w + 17) / 2;
    this.marker(x0 + 5, b.cy, family, { r: 5, color: ours && !soft ? t.on : undefined, hollow: o.hollow, under: ours ? (soft ? t.fill : t.line) : undefined });
    this.text(x0 + 17, b.cy, s, { size, weight, color: ours ? (soft ? t.text : t.on) : family === "published" ? "ink" : "ink2" });
    return b;
  }
  chipWidth(s, family, size = SIZE.small) { return layout(s, { size, weight: FAMILIES[family].tone !== "plain" ? 600 : 500 }).w + 39; }
  // Lays chips [label, family, options] in rows inside a width, and returns the box that they fill.
  chips(x, y, w, list, o = {}) {
    const size = o.size ?? SIZE.small, h = size * 1.95, gap = o.gap ?? 7, rows = [[]]; let cx = 0;
    for (const it of list) { const cw = this.chipWidth(it[0], it[1], size); if (cx && cx + cw > w) { rows.push([]); cx = 0; } rows[rows.length - 1].push([it, cw]); cx += cw + gap; }
    const H = rows.length * h + (rows.length - 1) * gap, top = o.v === "middle" ? y - H / 2 : y;
    if (!o.dry) rows.forEach((row, i) => { const rw = row.reduce((a, r) => a + r[1] + gap, -gap); let px = o.anchor === "middle" ? x + (w - rw) / 2 : x;
      for (const [it, cw] of row) { this.chip(px, top + i * (h + gap) + h / 2, it[0], it[1], { ...it[2], size, anchor: "start" }); px += cw + gap; } });
    return box(x, top, w, list.length ? H : 0);
  }
  // A row of keys: ["secret", "a party's secret"] for a role, ["rime", "Rime"] for a family, [3, "..."] for a badge.
  legend(x, y, w, items, o = {}) {
    let cx = x, cy = y + 9;
    for (const [k, s] of items) { const L = layout(s, { size: SIZE.small }), iw = L.w + 22;
      if (cx > x && cx + iw > x + w) { cx = x; cy += 24; }
      if (typeof k === "number") this.badge(cx + 8, cy, k, { r: 10 }); else if (FAMILIES[k]) this.marker(cx + 7, cy, k, { r: 5.5 }); else if (k === "hollow") this.circle(cx + 7, cy, 5, { stroke: "ink2", sw: 1.9 });
      else if (k === "filled") this.circle(cx + 7, cy, 5.5, { fill: "ink2" }); else if (k === "hatch") this.rect(cx, cy - 7, 14, 14, { fill: this.hatch(), stroke: "ink", sw: 1, r: 2 }); else this.sign(cx + 7, cy, k);
      this.text(cx + 22, cy, s, { size: SIZE.small, color: "ink2" }); cx += iw + (o.gap ?? 18); }
    return box(x, y, w, cy + 9 - y);
  }
}
