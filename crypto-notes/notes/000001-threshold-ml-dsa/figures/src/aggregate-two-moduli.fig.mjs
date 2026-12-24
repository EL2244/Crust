import { figure, OBSTACLE as O, SIZE } from "./kit.mjs";

// One commitment to short integers, its two views, and why they agree on the shared table.
export default figure({ alt: "One lattice commitment holds three tables of short integers. Keccak states are read modulo 2, digits of the keys modulo q, and the shared table both ways. Its two readings agree, since a multiple of q that is far shorter than q is zero." }, (f) => {
  const t = f.tone("stock"), p = f.tone("public");
  f.panel(20, 20, 600, 132);
  f.head(36, 42, "committed as short integers");
  const tab = (x, w, s, both) => { const b = f.rect(x, 62, w, 72, { r: 5, fill: both ? t.line : t.fill, stroke: t.line, sw: 1.4 });
    s.forEach((l, i) => f.text(b.cx, b.cy + (i - (s.length - 1) / 2) * 24, l, { anchor: "middle", size: SIZE.small, color: both ? "bg" : "ink" })); return b; };
  const k = tab(36, 170, ["Keccak states"]), s = tab(220, 200, ["**shared table**", "bits of $\\mathbf{z}$, $\\mathbf{h}$, $c$, $tr$, $\\mathbf{w}'$"], true), g = tab(434, 170, ["digits of the keys"]);

  const e = f.value(320, 196, "extracted as $\\bar{\\mathbf{u}} / \\bar{\\chi}$, both short", "stock");
  f.arrow(s.bottom, e.top, { sw: 2 });

  const a = f.step(155, 318, "SHAKE, UseHint, SampleInBall", { hard: O.hash, w: 270, size: SIZE.small });
  const b = f.step(485, 318, "ring equations; entries $x$ are bits", { tone: "stock", w: 270, size: SIZE.small });
  f.arrow([80, k.b], [80, a.t], { label: "mod 2", side: "right", size: SIZE.label });
  f.arrow([560, g.b], [560, b.t], { label: "mod $q$", side: "left", size: SIZE.label });
  f.arrow(e.at(0.3, 1), [220, a.t], { sw: 2 });
  f.arrow(e.at(0.7, 1), [420, b.t], { sw: 2 });
  f.text(230, 256, "mod 2", { anchor: "end" });
  f.text(410, 256, "mod $q$", { anchor: "start" });

  const y = 458, x0 = 70, x1 = 570, cx = 320;
  f.panel(20, 372, 600, 160);
  f.head(36, 396, "why both read the same bits");
  f.note(604, 396, "a coefficient of $\\bar{u} - \\bar{\\chi} x$", { anchor: "end" });
  f.line([x0 - 24, y], [x1 + 24, y], { stroke: "ink2" });
  f.rect(cx - 15, y - 20, 30, 40, { r: 4, fill: p.fill, stroke: p.line, sw: 1.4 });
  for (const [x, l] of [[x0, "$-q$"], [cx, "$0$"], [x1, "$q$"]]) { f.circle(x, y, 5.5, { fill: x === cx ? "ink" : "bg", stroke: "ink", sw: 1.8, layer: "top" }); f.text(x, y + 36, l, { anchor: "middle" }); }
  f.note(cx - 26, y - 22, "short, so inside the box", { anchor: "end" });
  f.note(cx + 26, y - 22, "a multiple of $q$, so on a dot", { anchor: "start" });
});
