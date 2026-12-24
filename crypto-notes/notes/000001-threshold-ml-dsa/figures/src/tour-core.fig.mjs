import { figure, SIZE, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

// The digits follow the profile for eight corrupt parties: four that name the cell and five below them. The public bits are an example.
// Three blocks are drawn, each dot stands for many coefficients, and the edges are drawn far wider than they are.
const noise = (k) => { const x = Math.sin(k * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
// One dot in each of n bands, in shuffled order.
const spread = (k, n, s) => ([...Array(n).keys()].sort((p, q) => noise(p + 31 * s) - noise(q + 31 * s))[k] + noise(k + 7 * s + 500)) / n;
export default figure({ alt: "A preprocessed digit value is a uniform shared value in blocks, with its top digits also in bits. An attempt opens the top bits of w minus this value and adds them to these digits, which gives the high bits. After the message the high bits open and give c. The low part, less c s2, opens block by block against a public window. One block passes, one fails, and the shut one returns to the pool. Past the window, Nunatak on cores opens psi and Serac tests one number." }, (f) => {
  const head = (y, s) => f.text(28, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o });
  const X0 = 206, X1 = 594, bw = 114, xs = [0, 1, 2].map((i) => X0 + i * (X1 - X0 - bw) / 2), lane = 613, fill = (t) => f.tone(t).fill;
  const cx = (k) => X0 + k * 25 + (k >= 4 ? 8 : 0), tail = cx(9);
  const bits = (y, s, tone) => [...s].forEach((b, k) => { f.rect(cx(k), y - 14, 22, 28, { fill: fill(tone), stroke: tone, sw: 1.3, r: 4 }); small(cx(k) + 11, y, b, { anchor: "middle", tone: b === "?" ? tone : undefined }); });
  const core = (y) => { bits(y, "?????????", "shared"); f.rect(tail, y - 14, X1 - tail, 28, { fill: fill("shared"), stroke: "shared", sw: 1.3, r: 4 }); f.sign((tail + X1) / 2, y, "shared"); };
  // A block of the digit value is a lying cylinder.
  const drum = (x, y, r) => { const k = r * 0.3, a = "A" + k + " " + r + " 0 0 ";
    f.path("M" + [x + k, y - r] + "H" + (x + bw - k) + a + "1 " + [x + bw - k, y + r] + "H" + (x + k) + a + "1 " + [x + k, y - r] + "Z", { fill: fill("shared"), stroke: "shared", sw: 1.4 });
    f.path("M" + [x + bw - k, y - r] + a + "0 " + [x + bw - k, y + r], { stroke: "shared", sw: 1.1 }); };
  const edge = (x, y, w, h) => { f.rect(x, y, w, h, { fill: f.hatch(), r: 0, opacity: 0.6 }); f.rect(x, y, w, h, { stroke: "ink", sw: 1.2, r: 0 }); };

  // Made ahead.
  const d = 46, r1 = 136;
  f.panel(12, 12, 616, 184); head(36, "Ahead: a digit value");
  f.note(28, 56, "uniform and shared,\ncut into blocks", { v: "top" });
  xs.forEach((x, i) => { drum(x, d, 19); small(x + bw / 2 + (i ? -4 : 4), d, ["new", "new", "from the pool"][i], { anchor: "middle", tone: "shared", size: SIZE.min }); });
  f.rect(xs[0] + 22, d - 19, 4, 38, { fill: "shared", r: 0 });
  for (const [a, b] of [[xs[0] + 22, X0], [xs[0] + 26, X1]]) f.line([a, d + 21], [b, r1 - 17], { stroke: "ink3", sw: 1, dash: "3 3" });
  f.note(X0 + 26, r1 - 30, "one coefficient");
  const add = f.step(146, r1, "adder", { hard: O.rounding, size: SIZE.small, anchor: "end", h: 32, badge: "left" });
  f.arrow(add.right, [X0 - 2, r1]); f.note(add.cx, r1 + 38, "reads no nonce", { anchor: "middle" });
  core(r1); f.brace([X0, r1 + 17], [tail - 3, r1 + 17], null, { tone: "shared" }); small((X0 + tail) / 2, r1 + 44, "top digits also in bits", { anchor: "middle", tone: "shared" });

  // One attempt.
  const Y = 208, r2 = Y + 66, r3 = r2 + 36, r4 = r3 + 45;
  f.panel(12, Y, 616, 176); head(Y + 26, "An attempt adds one public number");
  const v = f.value(28, r2, T`$[\mathbf{w}]\,-$ digit value`, "shared", { size: SIZE.small, anchor: "start", stack: false, h: 30 });
  f.arrow(v.right, [X0 - 2, r2], { tone: "public" });
  bits(r2, "011001101", "public"); small(tail - 3, r2 - 28, "top bits open", { anchor: "end", tone: "public" });
  f.rect(tail, r2 - 14, X1 - tail, 28, { stroke: "ink3", sw: 1.2, r: 4, dash: "4 3" }); f.note((tail + X1) / 2, r2, "dropped unsent", { anchor: "middle" });
  small(X0 - 12, r3, "+ digit value", { anchor: "end", tone: "shared" }); core(r3);
  f.line([X0 - 6, r3 + 22], [X1 + 4, r3 + 22], { stroke: "ink2" });
  const hi = f.value(X0, r4, T`$[\mathbf{w}_1]$`, "shared", { size: 16, anchor: "start", stack: false, w: 97, h: 30 });
  const lo = f.value(cx(4), r4, "low part", "shared", { size: SIZE.small, anchor: "start", stack: false, w: X1 - cx(4), h: 30 });

  // After the message.
  const Z = 396, r5 = Z + 34, top = Z + 78, H = 92, e = 14, mid = top + H / 2;
  f.panel(12, Z, 616, 246); head(r5, "After the message");
  const w1 = f.value(X0, r5, T`$\mathbf{w}_1$`, "public", { size: 16, anchor: "start", w: 60, h: 30 }), c = f.value(w1.r + 24, r5, "$c$", "public", { size: 16, anchor: "start", w: 46, h: 30 });
  const ps = f.value(X1, r5, T`$\psi'$, block by block`, "public", { size: SIZE.small, anchor: "end", h: 30 });
  f.arrow([w1.cx, hi.b], w1.top, { tone: "public" }); f.arrow(w1.right, c.left); f.arrow(c.right, ps.left); f.text((c.r + ps.l) / 2 - 3, r5 - 14, T`$-\,c[\mathbf{s}_2]$`, { size: 16, anchor: "middle", tone: "shared" });
  { const y = top - 6, m = ps.cx; f.path("M" + [X0, y] + "q0 -8 8 -8H" + (m - 8) + "q8 0 8 -8q0 8 8 8H" + (X1 - 8) + "q8 0 8 8", { stroke: "public" }); }
  f.arrow([ps.cx, lo.b], ps.top, { tone: "public" });
  xs.slice(0, 2).forEach((x, i) => { f.rect(x, top + e, bw, H - 2 * e, { fill: fill("public"), stroke: "public", sw: 1.3, r: 0 }); edge(x, top, bw, e); edge(x, top + H - e, bw, e);
    for (let k = 0; k < 24; k++) { const px = x + 7 + k * (bw - 14) / 23;
      if (i && k === 15) f.circle(px, top + e / 2, 5.5, { fill: "ink", stroke: "panel", sw: 2, layer: "top" });
      else f.circle(px, top + e + 5 + spread(k, 24, i) * (H - 2 * e - 10), 2.5, { fill: "public", layer: "top" }); } });
  drum(xs[2], mid, 30); f.sign(xs[2] + bw / 2 - 5, mid, "shared", 8);
  f.arrow([xs[0] + bw, mid], [xs[1], mid], { color: "ink", gap: 3 });
  const sx = (xs[1] + bw + xs[2]) / 2; for (const s of [1, -1]) f.line([sx - 5, mid - 5 * s], [sx + 5, mid + 5 * s], { stroke: "ink", sw: 2.2 });
  for (const y of [top + e / 2, top + H - e / 2]) f.note(X0 - 10, y, "edge of the cell", { anchor: "end" });
  const win = small(X0 - 10, mid, "public window", { tone: "public", weight: 600, anchor: "end" }); f.badge(win.l - 20, mid, O.reject);
  [["passes", "public"], ["fails: attempt ends"], ["stays shut", "shared"]].forEach(([s, tone], i) => small(xs[i] + bw / 2, top + H + 18, s, { weight: 600, anchor: "middle", tone }));
  f.brace([X0, top + H + 30], [xs[1] + bw + 10, top + H + 30]); f.note((X0 + xs[1] + bw + 10) / 2, top + H + 58, "opened, so spent", { anchor: "middle" }); small(xs[2] + bw / 2, top + H + 58, "back to the pool", { anchor: "middle", tone: "shared" });
  f.arrow([X1, mid], [X1, d], { via: [[lane, mid], [lane, d]], tone: "shared", sw: 2 });

  // The other half of the key.
  const U = 654, a = U + 64, b = a + 44;
  f.panel(12, U, 616, 138); head(U + 26, T`If all blocks pass, only $c\mathbf{s}_1$ is left`);
  f.chip(28, a, "Nunatak on cores", "gyre", { anchor: "start" }); f.chip(28, b, "Serac", "moulin", { anchor: "start" });
  const W = 140; f.rect(X0 + 13, a - 14, W - 26, 28, { fill: fill("public"), stroke: "public", sw: 1.3, r: 0 }); edge(X0, a - 14, 13, 28); edge(X0 + W - 13, a - 14, 13, 28);
  for (let k = 0; k < 22; k++) f.circle(X0 + 19 + k * (W - 38) / 21, a - 9 + 18 * spread(k, 22, 5), 2.2, { fill: "public", layer: "top" });
  small(X0 + W + 16, a, T`$\psi$ opens: a public range check`, { tone: "public" });
  const t = f.value(X0, b, T`$[\theta]$`, "shared", { size: 16, anchor: "start", stack: false, w: 56, h: 30 }), bit = f.value(X0 + W, b, "$[b]$", "shared", { size: 16, anchor: "end", stack: false, w: 56, h: 30 });
  f.arrow(t.right, bit.left, { tone: "shared" });
  small(X0 + W + 16, b, "one number gives the accept bit", { tone: "shared" });
});
