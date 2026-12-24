import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// Units are cells of width M_1. The true mask is thousands of cells wide, and the drawing takes 1.3.
const DATA = { cells: 9, phase: 4.22, landing: 5.64, width: 1.3 };

export default figure({ alt: "A number line cut into cells of width M1. A dealt Gaussian mask, many cells wide, moves the phase of the nonce's ciphertext to a new point. The position inside the cell is opened and is uniform. The index of the cell stays shared, and is a discrete Gaussian around the scaled nonce plus a known shift." }, (f) => {
  const { cells, phase, landing, width } = DATA, x0 = 20, w = 600, px = (v) => x0 + w * v / cells, base = 176, H = 132, h = 30;
  const bell = (v) => Math.exp(-((v - phase) ** 2) / (2 * width * width)), cell = Math.floor(landing);
  const pts = curve(bell, 0, cells).map(([v, d]) => [px(v), base - h / 2 - 4 - H * d]);
  f.poly([[px(0), base - h / 2 - 4], ...pts, [px(cells), base - h / 2 - 4]], { fill: "shared", sw: 0, opacity: 0.13, layer: "back" });
  f.poly(pts, { open: true, stroke: "shared", sw: 2 });
  f.text(px(phase - 1.75), 58, T`dealt mask $[\boldsymbol{\rho}]$`, { anchor: "end", tone: "shared", weight: 600 });
  for (let k = 0; k < cells; k++) f.rect(px(k), base - h / 2, w / cells, h, { fill: k === cell ? f.tone("shared").fill : k % 2 ? "panel" : "bg", stroke: k === cell ? "shared" : "ink3", sw: k === cell ? 2 : 0.8, r: 0, layer: k === cell ? "mid" : "back" });
  f.circle(px(phase), base, 6, { fill: "shared", stroke: "bg", sw: 1.5, layer: "top" }); f.circle(px(landing), base, 6, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" });
  f.arrow([px(phase), base - 8], [px(landing), base - 8], { bend: -0.42, tone: "shared", sw: 2, label: T`$+[\boldsymbol{\rho}]$`, labelTone: "shared" });
  f.text(px(phase) + 30, base + h / 2 + 8, T`$[\boldsymbol{\varphi}] \approx M_1\kappa\mathbf{x}$`, { anchor: "end", v: "top" });
  f.rect(px(cell), base + h / 2 + 5, px(landing) - px(cell), 7, { fill: "public", r: 2 });
  f.brace([px(1), base + h / 2 + 2], [px(2), base + h / 2 + 2], "$M_1$");

  const top = 292, ph = 150, pw = 290, xr = 330, yb = top + ph - 34;
  f.panel(x0, top, pw, ph + 8); f.panel(xr, top, pw, ph + 8);
  const nu = f.value(x0 + pw / 2, top - 14, T`$\boldsymbol{\nu}$: place in the cell`, "public", { size: 15 });
  const yy = f.value(xr + pw / 2, top - 14, T`$[\bar{\mathbf{y}}]$: index of the cell`, "shared", { size: 15 });
  const mid = (px(cell) + px(landing)) / 2;
  f.arrow([mid, base + h / 2 + 14], nu.top, { via: [[mid, 242], [nu.cx, 242]], tone: "public" });
  f.arrow([px(cell + 1) - 9, base + h / 2 + 2], yy.top, { via: [[px(cell + 1) - 9, 228], [yy.cx, 228]], tone: "shared" });

  const a = x0 + 34, b = x0 + pw - 34, t = f.tone("public");
  f.rect(a, yb - 52, b - a, 52, { fill: t.fill, stroke: "public", sw: 1.6, r: 0 }); f.line([a - 14, yb], [b + 14, yb], { stroke: "ink2" });
  f.text((a + b) / 2, yb - 26, "opened, and uniform", { anchor: "middle", tone: "public", weight: 600 });
  f.text(a, yb + 8, "$0$", { anchor: "middle", v: "top", size: 15 }); f.text(b, yb + 8, "$M_1$", { anchor: "middle", v: "top", size: 15 });

  const c = phase - (landing - cell), qx = (k) => xr + 22 + (pw - 44) * k / (cells - 1), g = (k) => Math.exp(-((k - c) ** 2) / (2 * width * width));
  f.poly(curve(g, 0, cells - 1).map(([v, d]) => [qx(v), yb - 74 * d]), { open: true, stroke: "ink3", sw: 1.2, dash: "3 3" });
  for (let k = 0; k < cells; k++) { f.line([qx(k), yb], [qx(k), yb - 74 * g(k)], { stroke: "shared", sw: 2.5 }); f.circle(qx(k), yb - 74 * g(k), 3.6, { fill: "shared", layer: "top" }); }
  f.line([xr + 12, yb], [xr + pw - 12, yb], { stroke: "ink2" });
  f.text(qx(c), yb + 8, T`Gaussian around $\kappa\mathbf{x}$ + known shift`, { anchor: "middle", v: "top", size: 15, tone: "shared", weight: 600 });
});
