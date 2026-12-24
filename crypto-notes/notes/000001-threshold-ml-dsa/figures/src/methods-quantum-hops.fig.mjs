import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A quantum adversary acts exactly like its shadow, a classical program that reads the whole hash table. Below, a chain of game hops. Statistical hops keep their classical cost, reductions keep their advantage and double their queries, and three hops that count queries take a quantum bound." }, (f) => {
  // the adversary and its shadow
  f.panel(20, 14, 600, 132);
  const A = f.party(92, 70, T`$\lvert\psi\rangle$`, { corrupt: true, r: 25, size: 17 }), S = f.party(388, 70, T`$\psi$`, { corrupt: true, r: 25, size: 17 });
  const table = (x, all) => { for (let i = 0; i < 6; i++) f.rect(x + (i % 2) * 30, 38 + Math.floor(i / 2) * 22, 27, 19, { fill: all ? f.tone("public").fill : "bg", stroke: all ? "public" : "ink3", sw: 1.2, r: 3 }); };
  table(206, false); table(502, true);
  f.path("M122 70 q7 -11 14 0 t14 0 t14 0 t14 0 t14 0", { stroke: "ink2" }); f.arrow([190, 70], [203, 70], { gap: 0 });
  for (const y of [48, 70, 92]) f.arrow([416, 70], [499, y], { sw: 1.2 });
  f.text(320, 70, "$=$", { size: 26, anchor: "middle" });
  f.note(170, 124, "quantum adversary", { anchor: "middle" }); f.note(470, 124, T`its shadow reads all of $H$`, { anchor: "middle" });
  // the chain
  const x = 48, top = 214, dy = 52, cx = 392, qx = 530;
  f.note(cx, 176, "classical", { anchor: "middle" }); f.note(qx, 176, "quantum", { anchor: "middle" });
  f.line([20, 192], [620, 192], { stroke: "rule", sw: 1 });
  const rows = [
    ["rule", T`no collision on $\mu$`, T`$Q^2\delta/2$`, T`$8DQ^2\delta$`],
    ["rule", "seeds stay hidden", T`$Q\varepsilon$`, T`$4DQ\varepsilon$`],
    ["free", "simulate the MPC", "same cost"],
    ["rule", T`program $H(\mu, \mathbf{w}_1)$`, T`$QW$`, T`$\sqrt{QW}$`],
    ["free", "key-free responses", "same cost"],
    ["red", "MLWE", T`$kQ$ queries`, T`$2kQ$ queries`],
    ["red", "SelfTargetMSIS", T`$kQ$ queries`, T`$2kQ$ queries`],
  ];
  f.line([x, top - 8], [x, top + rows.length * dy - 30], { stroke: "ink3", sw: 1.5, layer: "back" });
  rows.forEach((r, i) => { const y = top + 10 + i * dy;
    if (r[0] === "rule") { f.rect(470, y - 19, 122, 38, { fill: f.tone("budget").fill, stroke: "budget", sw: 1.3, r: 7 }); f.circle(x, y, 8, { fill: "budget", stroke: "bg", sw: 2, layer: "top" }); }
    else if (r[0] === "red") { f.rect(x - 8, y - 8, 16, 16, { fill: "stock", stroke: "bg", sw: 2, r: 2, layer: "top" }); }
    else f.circle(x, y, 7, { fill: "bg", stroke: "ink3", sw: 2, layer: "top" });
    f.text(x + 24, y, r[1], { color: r[0] === "free" ? "ink2" : "ink" });
    if (r[0] === "free") { f.note((cx + qx) / 2, y, r[2], { anchor: "middle", halo: true }); f.line([cx - 40, y], [qx + 62, y], { stroke: "rule", sw: 1.5, layer: "back" }); }
    else { f.text(cx, y, r[2], { anchor: "middle", size: r[0] === "red" ? 15 : 17, color: "ink2" }); f.text(qx, y, r[3], { anchor: "middle", size: r[0] === "red" ? 15 : 17 }); }
  });
  const ly = top + rows.length * dy + 6;
  f.circle(30, ly, 7, { fill: "bg", stroke: "ink3", sw: 2 }); f.note(44, ly, "statistical");
  f.circle(172, ly, 7, { fill: "budget" }); f.note(186, ly, "counts queries");
  f.rect(338, ly - 7, 14, 14, { fill: "stock", r: 2 }); f.note(360, ly, "pointwise reduction");
});
