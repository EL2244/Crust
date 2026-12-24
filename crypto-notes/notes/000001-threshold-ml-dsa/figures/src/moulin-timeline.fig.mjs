import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "The life of an unaided Moulin key. Key generation runs once among all parties. A signer set prepares a batch of attempts before any message. After the message each attempt takes four rounds, in which a party sends 4,224, 6, 17 and 7,040 bytes." }, (f) => {
  const k = f.step(112, 52, "**key generation** once, all $N$ parties", { tone: "shared", w: 184, h: 64, size: SIZE.small, hard: true });
  const b = f.step(416, 52, "**batch** of 4 to 32 attempts, by $T$ or more parties: 20 rounds, 62 MB for 32", { tone: "shared", w: 368, h: 64, size: SIZE.small, hard: true });
  f.arrow(k.right, b.left);
  const y0 = 116; f.line([20, y0], [620, y0], { stroke: "ink", sw: 2, dash: "1 6" });
  f.text(320, y0, "message arrives: all that follows is linear", { weight: 600, size: SIZE.small, anchor: "middle", halo: true });
  const lx = 20, bx = 196, scale = 250 / 7040, rows = [
    ["1", "mask on $\\mathbf{w}$", 4224, "4,224 B", "$\\mathbf{w}$, offset, $c$"],
    ["2", "$v = \\theta + E + r$", 6, "6 B", "$v$, admitted cells"],
    ["3", "$\\delta - \\phi$", 17, "17 B", "a uniform value"],
    ["4", "$\\mathbf{z}$ + release mask", 7040, "7,040 B", "$\\mathbf{z}$, or noise"]];
  f.note(lx, 152, "round", { weight: 600 }); f.note(lx + 58, 152, "share sent", { weight: 600 }); f.note(bx + 12, 152, "bytes from each party, to scale", { weight: 600 }); f.note(620, 152, "what opens", { weight: 600, anchor: "end" });
  rows.forEach(([r, s, n, t, o], i) => { const y = 194 + i * 50, w = Math.max(n * scale, 2);
    if (i % 2 === 0) f.panel(12, y - 25, 616, 50, { r: 6 });
    f.circle(lx + 16, y, 13, { stroke: "ink2", fill: "bg" }); f.text(lx + 16, y, r, { size: SIZE.small, weight: 600, anchor: "middle" });
    f.text(lx + 58, y, s, { size: SIZE.small, tone: "shared" });
    f.rect(bx + 12, y - 10, w, 20, { fill: "shared", r: n > 100 ? 3 : 0 });
    if (n > 1000) f.text(bx + 12 + w - 8, y, t, { size: SIZE.min, weight: 600, anchor: "end", color: f.tone("shared").on }); else f.text(bx + 22, y, t, { size: SIZE.min, weight: 600 });
    f.text(620, y, o, { size: SIZE.small, tone: "public", anchor: "end", weight: 500 }); });
  f.note(320, 392, "If the attempt fails, the next one starts at round 1.", { anchor: "middle" });
});
