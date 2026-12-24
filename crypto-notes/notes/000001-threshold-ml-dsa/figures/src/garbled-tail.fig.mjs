import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;
export default figure({ alt: "The input of the challenge hash in seven blocks. Five run in the clear. The last two hold the hidden tail and run in a garbled circuit with SampleInBall, whose output wires release the test value, its labels and the response." }, (f) => {
  const w = 76, g = 8, x0 = 30, y = 60;
  for (let i = 0; i < 7; i++) { const x = x0 + i * (w + g); f.rect(x, y, w, 40, { fill: f.tone("public").fill, stroke: "public", r: 4 }); f.text(x + w / 2, y + 20, String(i + 1), { size: 14, anchor: "middle" }); }
  const tx = x0 + 5 * (w + g) + w - 14; f.rect(tx, y, 14, 40, { fill: f.tone("shared").line, r: 2, opacity: 0.55 }); f.rect(x0 + 6 * (w + g), y, 22, 40, { fill: f.tone("shared").line, r: 2, opacity: 0.55 });
  f.text(x0, 30, T`$\mu \Vert \mathbf{w}_1$ in blocks of 136 bytes`, { size: 14 });
  f.text(610, 30, "hidden tail, 224 bits", { size: 14, anchor: "end", tone: "shared", weight: 600 });
  f.brace([x0, 106], [x0 + 5 * (w + g) - g, 106], "five permutations in the clear");
  f.panel(250, 164, 360, 96, { stroke: "ink", sw: 2.4 });
  const k = f.step(340, 224, "two permutations", { w: 150, h: 40, size: 14 }), s = f.step(520, 224, "SampleInBall", { w: 140, h: 40, size: 14 });
  f.arrow(k.right, s.left, {}); f.arrow([530, 106], [530, 162], { tone: "shared" });
  const st = f.value(120, 214, "labels of the state", "secret", { size: 14 }); f.arrow(st.right, [248, 214], { tone: "secret" });
  f.text(120, 250, "the one online message", { size: 14, anchor: "middle", color: "ink2" });
  f.text(264, 184, "garbled ahead by each garbler", { size: 14, color: "ink2" });
  const a = f.value(200, 330, T`$v$ and its labels`, "public", { size: 14 }), z = f.value(470, 330, T`$\mathbf{z}$ on a pass`, "public", { size: 14 });
  f.arrow([400, 262], a.top, { via: [[400, 286], [a.cx, 286]] }); f.arrow([470, 262], z.top, { label: T`wires of $c$` }); f.arrow(a.right, z.left, { label: "tables", tone: "public" });
});
