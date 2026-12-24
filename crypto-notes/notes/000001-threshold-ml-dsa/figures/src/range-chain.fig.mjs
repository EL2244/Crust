import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A chain of blocks is cut into ranges of heights. For each range the validators deal one key and its nonces ahead of time, a fixed root key signs a certificate for that key, and each block then spends one nonce." }, (f) => {
  const root = f.value(320, 38, "root key", "shared", { weight: 600 });
  const y = 236, bw = 30, gap = 7, n = 16, x0 = 26, per = 8;
  for (let r = 0; r < 2; r++) { const l = x0 + r * per * (bw + gap), w = per * (bw + gap) - gap, cx = l + w / 2;
    const k = f.value(cx, 112, "certificate: key, list, heights", "budget", { size: 15 });
    f.arrow(r ? root.at(0.8, 1) : root.at(0.2, 1), k.top);
    if (!r) f.note(190, 58, "signs once per range", { anchor: "end" });
    for (let i = 0; i < per; i++) { const x = l + i * (bw + gap) + bw / 2, used = r === 0 || i < 3;
      f.circle(x, 166, 7, { fill: used ? "bg" : "shared", stroke: "shared", sw: 1.6 });
      if (used) f.arrow([x, 175], [x, y - 17], { tone: "budget", sw: 1.4, gap: 1 });
      f.rect(x - bw / 2, y - 15, bw, 30, { fill: used ? f.tone("stock").fill : "bg", stroke: used ? "stock" : "ink3", dash: used ? undefined : "3 3", r: 4, sw: 1.3 });
      if (i + r * per < n - 1) f.line([x + bw / 2, y], [x + bw / 2 + gap, y], { stroke: "ink3" }); }
    f.brace([l, y + 22], [l + w, y + 22], r ? "next range, next key" : "one range, one key"); }
  f.circle(27, y + 83, 7, { fill: "shared", stroke: "shared", sw: 1.6 }); f.note(42, y + 83, "a dealt nonce");
  f.circle(177, y + 83, 7, { fill: "bg", stroke: "shared", sw: 1.6 }); f.note(192, y + 83, "spent on one block");
});
