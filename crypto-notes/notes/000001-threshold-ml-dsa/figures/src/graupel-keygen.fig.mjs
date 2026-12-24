import { figure } from "./kit.mjs";
const T = String.raw;

// Sizes are nearly the same for all T and N.
const DATA = { secrets: "222,784 small integers", upload: "269 MB of rows each" };

export default figure({ alt: "Key generation. A small MPC makes the vector of secrets in shared form. It opens under masks that T parties draw. A public linear map stretches each short piece into table rows, and the rows add up to the table. Three coins then test that the errors are short, that the rows fit the shared secrets, and that the tested values were opened truly." }, (f) => {
  const L = 92, x0 = 236, w = 384, h = 34, y0 = 136, dy = 52;
  const xi = f.value(L, 46, T`$[\Xi]$`, "shared", { w: 92 });
  f.text(L + 62, 34, "**small MPC**, nonlinear"); f.note(L + 62, 58, DATA.secrets);
  const bar = (y, s, tone, o = {}) => { const t = f.tone(tone), b = f.rect(x0, y - h / 2, w, h, { fill: t.fill, stroke: t.line, sw: o.sw ?? 1.3, r: 5 });
    for (let k = 1; k < 24; k++) if (k < 7 || k > 17) f.line([x0 + w * k / 24, y - h / 2 + 6], [x0 + w * k / 24, y + h / 2 - 6], { stroke: tone, sw: 0.8, opacity: 0.45 });
    f.text(b.cx, b.cy, s, { anchor: "middle" }); return b; };
  const rows = [
    [T`$\mathbf{o}$`, "public", T`$\phi(\mathbf{o})$`, "public"],
    [T`$\mathbf{a}^{(1)}$`, "secret", T`$\phi(\mathbf{a}^{(1)}) + \mathbf{e}^{(1)}$`, "encrypted"],
    null,
    [T`$\mathbf{a}^{(T)}$`, "secret", T`$\phi(\mathbf{a}^{(T)}) + \mathbf{e}^{(T)}$`, "encrypted"],
  ];
  let y = y0, first, last;
  rows.forEach((r, i) => {
    if (!r) { for (const x of [L, x0 + w / 2]) for (const d of [-7, 0, 7]) f.circle(x, y - 12 + d, 1.6, { fill: "ink2" }); f.note(x0 + w, y - 12, DATA.upload, { anchor: "end" }); y += 28; return; }
    const a = f.value(L, y, r[0], r[1], { w: 92, h }), b = bar(y, r[2], r[3]);
    f.poly([[a.r + 5, y - 5], [b.l - 5, y - h / 2], [b.l - 5, y + h / 2], [a.r + 5, y + 5]], { fill: r[1], sw: 0, opacity: 0.16, layer: "back" });
    f.text((a.r + b.l) / 2 + 10, y, T`$\phi$`, { anchor: "middle" });
    if (i) f.text(30, y, "$+$", { anchor: "middle" });
    first ??= a; last = a; y += dy;
  });
  f.arrow(xi.bottom, first.top, { label: "open under masks", side: "right" });
  f.note(x0 + w, y0 - 30, "computed by all", { anchor: "end" });
  const ys = last.b + 14;
  f.line([x0, ys], [x0 + w, ys], { stroke: "ink", sw: 2 }); f.line([L - 46, ys], [L + 46, ys], { stroke: "ink", sw: 2 });
  const yt = ys + 14 + h / 2, tab = bar(yt, T`table $= \phi(\Xi) + \mathbf{e}$`, "encrypted", { sw: 2.25 });
  f.text(L, yt - 8, T`$\Xi$`, { anchor: "middle" }); f.note(L, yt + 14, "never opened", { anchor: "middle" });

  const yg = yt + 104, X = [116, 320, 524];
  f.panel(20, yt + 42, 600, 116);
  f.text(32, yt + 60, "three coins, checked on the MPC's MACs", { size: 15, weight: 600, color: "ink2" });
  const g = [["$\\mathbf{e}$ short?", "random projection"], ["rows fit $[\\Xi]$?", "random relations"], ["openings true?", "one MAC check"]].map(([s, n], i) => {
    const b = f.gate(X[i], yg - 4, s, { size: 15, tone: "shared" }); f.note(X[i], b.b + 14, n, { anchor: "middle" }); return b; });
  f.arrow(g[0].right, g[1].left); f.arrow(g[1].right, g[2].left);
});
