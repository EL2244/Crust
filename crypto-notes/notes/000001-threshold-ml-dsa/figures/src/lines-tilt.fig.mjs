import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Relative to a Gaussian, the density of a nonce made of signs is a comb of spikes. One honest party's noise smooths it to a nearly flat curve. Rejection shifts this curve slightly, so only the mismatch of its ripples leaks." }, (f) => {
  const x0 = 48, x1 = 600, X = (u) => x0 + (x1 - x0) * (u + 3) / 6;
  const row = (y, title) => { f.panel(20, y, 600, 150); f.head(36, y + 24, title); f.line([x0, y + 96], [x1, y + 96], { stroke: "ink3", dash: "3 4" }); f.note(36, y + 96, "1", { anchor: "middle" }); };
  row(14, "the nonce alone");
  for (let j = -14; j <= 14; j++) { const u = j / 5, h = 62 + 16 * Math.cos(2.1 * u); f.line([X(u), 14 + 136], [X(u), 14 + 136 - h], { stroke: "shared", sw: 2.4 }); }
  row(176, "with one honest party's noise");
  const F = (u) => 13 * Math.cos(2.1 * u) + 6 * Math.cos(4.6 * u + 0.6), y = 176 + 96, d = 0.16, us = Array.from({ length: 121 }, (_, j) => -3 + j / 20);
  f.poly([...us.map((u) => [X(u), y - F(u)]), ...us.slice().reverse().map((u) => [X(u), y - F(u - d)])], { fill: f.tone("budget").fill, stroke: "none", sw: 0 });
  f.poly(us.map((u) => [X(u), y - F(u)]), { open: true, stroke: "shared", sw: 2.2 });
  f.poly(us.map((u) => [X(u), y - F(u - d)]), { open: true, stroke: "public", sw: 2.2 });
  f.text(600, 176 + 24, T`simulated $F(\bar{\mathbf{z}})$`, { tone: "shared", size: SIZE.small, anchor: "end" });
  f.text(600, 176 + 46, T`real $F(\bar{\mathbf{z}} - \tilde{\boldsymbol{\nu}})$`, { tone: "public", size: SIZE.small, anchor: "end" });
  f.note(320, 176 + 134, "the shaded mismatch is all that leaks", { anchor: "middle" });
});
