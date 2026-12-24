import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A short key hashes to a pad and a mask; a coin opens later and fixes the check value." }, (f) => {
  const coin = 330;
  f.panel(20, 20, coin - 20, 236); 
  f.note(30, 36, "before the coin", { weight: 600 }); f.note(610, 36, "after the coin", { weight: 600, anchor: "end" });
  f.line([coin, 20], [coin, 372], { stroke: "ink", sw: 2, dash: "1 6" });
  const k = f.value(76, 130, T`$\kappa$`, "secret"), h = f.step(150, 130, T`$H$`);
  const x = f.value(250, 92, T`pad $[x]$`, "shared"), r = f.value(250, 168, T`mask $[r]$`, "shared");
  f.arrow(k.right, h.left); f.arrow(h.right, x.left); f.arrow(h.right, r.left);
  f.note(76, 160, "32 bytes", { anchor: "middle", v: "top" });
  const D = f.value(coin, 226, T`coin $\Delta$`, "public");
  const d = f.value(470, 130, T`$\chi = r + \Delta x$`, "public");
  f.arrow(x.right, [d.l, d.cy - 8]); f.arrow(r.right, [d.l, d.cy + 8]); f.arrow(D.right, d.bottom, { via: [[d.cx, D.cy]] });
  f.note(d.cx, d.t - 8, "check value, in the table", { anchor: "middle", v: "bottom" });
  f.note(600, 226, T`a vote shows $\kappa$`, { anchor: "end" });
  f.head(30, 284, T`A false key $\kappa'$ with $x' \ne x$`, { size: 15 });
  f.note(30, 304, T`hashed before: $x', r'$ are fixed, and $\Delta (x' - x)$ is uniform`, { v: "top", width: coin - 46 });
  f.note(coin + 16, 304, T`hashed after: $\Delta, \chi$ are fixed, and $r'$ is uniform`, { v: "top", width: 270 });
  f.text(coin, 390, T`either way it fits with chance $3329^{-21}$`, { anchor: "middle", weight: 600 });
});
