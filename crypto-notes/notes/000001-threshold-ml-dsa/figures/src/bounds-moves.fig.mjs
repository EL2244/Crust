import { figure } from "./kit.mjs";
import { curve, ring } from "./charts.mjs";

// A fixed pseudo-random sequence, so that the figure is the same at each build.
const rnd = (() => { let s = 12345; return () => (s = (s * 1103515245 + 12345) % 2147483648) / 2147483648; })();
const gauss = () => Math.sqrt(-2 * Math.log(rnd() + 1e-9)) * Math.cos(2 * Math.PI * rnd());
const cloud = Array.from({ length: 46 }, () => [gauss(), gauss()]).map(([a, b]) => [Math.max(-2.4, Math.min(2.4, a)), Math.max(-2.4, Math.min(2.4, b))]);

export default figure({ alt: "Six tools behind most of the lower bounds: swap a skipped hash query, copy the coalition, count entropy, use that short values do not wrap, average the responses, and take the lower envelope." }, (f) => {
  const W = 295, H = 206, gap = 10;
  const cell = (i, name, gives) => { const x = 20 + (i % 2) * (W + gap), y = 16 + Math.floor(i / 2) * (H + gap);
    f.panel(x, y, W, H); f.head(x + 16, y + 152, name); f.note(x + 16, y + 168, gives, { v: "top", width: W - 28 }); return [x, y]; };

  // Swap.
  let [x, y] = cell(0, "Swap a skipped query", "limits rounds and aggregates");
  const h1 = f.step(x + 80, y + 38, "$H(\\mu, \\mathbf{w}_1)$", { size: 15, dash: "4 3" }), h2 = f.step(x + 80, y + 96, "$H(\\mu^\\ast, \\mathbf{w}_1)$", { size: 15, hard: true });
  const c = f.value(x + 244, y + 38, "$\\tilde{c}$", "public");
  f.line(h1.right, [h1.r + 26, h1.cy], { stroke: "ink3", dash: "3 4" });
  for (const s of [1, -1]) f.line([h1.r + 30, h1.cy - 6 * s], [h1.r + 42, h1.cy + 6 * s], { stroke: "ink", sw: 2 });
  f.arrow(h2.right, c.bottom, { via: [[c.cx, h2.cy]], tone: "public", sw: 2 });

  // Copy.
  [x, y] = cell(1, "Copy the coalition", "limits counts and committees");
  for (let k = 0; k < 3; k++) { const cx = x + 57 + 90 * k;
    f.rect(cx - 41, y + 18, 82, 102, { stroke: "ink3", dash: "4 3", r: 10 });
    f.party(cx, y + 44, String(k + 1), { r: 14 });
    for (const d of [-23, 0, 23]) f.party(cx + d, y + 94, "", { r: 9.5, corrupt: true }); }

  // Count.
  [x, y] = cell(2, "Count entropy", "limits bytes");
  cloud.slice(0, 40).forEach(([a, b]) => f.circle(x + 58 + 15 * a, y + 68 + 18 * b, 2.4, { fill: "secret", opacity: 0.75 }));
  f.poly([[x + 110, y + 22], [x + 176, y + 58], [x + 274, y + 58], [x + 274, y + 78], [x + 176, y + 78], [x + 110, y + 114]], { open: true, stroke: "ink", sw: 2 });
  f.text(x + 228, y + 98, "$L$ bits", { size: 15, anchor: "middle" });
  for (const d of [198, 224, 250]) f.circle(x + d, y + 68, 2.6, { fill: "secret" });

  // No wrap.
  [x, y] = cell(3, "Short values do not wrap", "limits joint nonces and shares");
  ring(f, { cx: x + 66, cy: y + 72, r: 42, arcs: [{ from: -0.07, to: 0.07, role: "secret" }], label: "mod $q$" });
  f.arrow([x + 126, y + 72], [x + 166, y + 72]);
  f.line([x + 178, y + 72], [x + 278, y + 72], { stroke: "rule", sw: 8, cap: "butt" }); f.line([x + 208, y + 72], [x + 248, y + 72], { stroke: "secret", sw: 8, cap: "butt" });
  f.text(x + 228, y + 98, "over $\\mathbb{Z}$", { size: 15, anchor: "middle" });

  // Average.
  [x, y] = cell(4, "Average the responses", "limits the life of a key");
  cloud.forEach(([a, b]) => f.circle(x + 72 + 20 * a, y + 68 + 19 * b, 2.4, { fill: "public", opacity: 0.75 }));
  f.arrow([x + 140, y + 68], [x + 204, y + 68], { label: "mean" });
  f.circle(x + 242, y + 68, 15, { stroke: "public", dash: "3 3" }); f.circle(x + 242, y + 68, 5.5, { fill: "secret", layer: "top" });
  f.text(x + 242, y + 100, "$\\mathbf{s}$", { anchor: "middle" });

  // Envelope.
  [x, y] = cell(5, "Take the lower envelope", "limits pass rates");
  const bell = (m) => (t) => Math.exp(-(t - m) * (t - m) / 2), px = (t) => x + W / 2 + 30 * t, py = (v) => y + 118 - 92 * v, ms = [-1.1, -0.4, 0.4, 1.1];
  const env = curve((t) => Math.min(...ms.map((m) => bell(m)(t))), -4.2, 4.2);
  f.poly([[px(-4.2), py(0)], ...env.map((p) => [px(p[0]), py(p[1])]), [px(4.2), py(0)]], { fill: "public", sw: 0, opacity: 0.4 });
  ms.forEach((m) => f.poly(curve(bell(m), -4.2, 4.2).map((p) => [px(p[0]), py(p[1])]), { open: true, stroke: "secret", sw: 1.6 }));
  f.line([px(-4.3), py(0)], [px(4.3), py(0)], { stroke: "ink3" });
});
