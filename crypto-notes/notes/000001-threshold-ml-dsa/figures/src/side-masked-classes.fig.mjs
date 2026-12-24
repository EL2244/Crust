import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Nine honest signers answer on one nonce in two views. Split five and four, all nine replies are uniform under their masks. Split six and three, the class of six shows one of four directions of its response and the class of three shows nothing. All nine in one view show the whole response." }, (f) => {
  const x = (i, k) => 50 + 36 * i + (i >= k ? 22 : 0), rows = [[5, 0, "nothing"], [6, 1, "one direction of four"], [9, 4, T`all of $\mathbf{z}$`]];
  f.note(36, 30, "nine honest signers, by view", { weight: 600 });
  f.note(424, 30, "what shows of a row", { weight: 600 });
  rows.forEach(([k, shown, s], r) => {
    const y = 84 + 104 * r;
    f.panel(20, y - 34, 600, 92);
    for (let i = 0; i < 9; i++) f.party(x(i, k), y - 4, i < k ? "A" : "B", { r: 14 });
    f.brace([x(0, k) - 15, y + 14], [x(k - 1, k) + 15, y + 14], null, { tone: shown ? "public" : "ink3" });
    f.note((x(0, k) + x(k - 1, k)) / 2, y + 44, "class of " + k, { anchor: "middle" });
    if (k < 9) { f.brace([x(k, k) - 15, y + 14], [x(8, k) + 15, y + 14], null, { tone: "ink3" }); f.note((x(k, k) + x(8, k)) / 2, y + 44, "class of " + (9 - k), { anchor: "middle" }); }
    for (let c = 0; c < 4; c++) { const on = c < shown, cx = 424 + 44 * c;
      f.rect(cx, y - 20, 36, 32, on ? { fill: f.tone("public").fill, stroke: "public", sw: 1.8, r: 5 } : { fill: "bg", stroke: "ink3", sw: 1.2, r: 5, dash: "3 3" });
      if (on) f.sign(cx + 18, y - 4, "public", 6); }
    f.text(508, y + 36, s, { anchor: "middle", size: 15, tone: shown ? "public" : undefined, color: "ink2", weight: 600 });
  });
});
