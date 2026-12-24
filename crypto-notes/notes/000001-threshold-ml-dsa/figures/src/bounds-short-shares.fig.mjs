import { figure } from "./kit.mjs";
export default figure({ alt: "A key bit is split into r and the key less r. A uniform second share wraps modulo 5 and takes the same values under both keys. A short second share slides by one step with the key, and its end values show the key." }, (f) => {
  const X = (v) => 240 + v * 72, h = 40, w = 52, gap = 62;
  const row = (y, cols, label, mark) => {
    f.text(24, y + h / 2, label);
    for (const v of cols) { const t = mark.includes(v) ? "public" : "secret"; f.rect(X(v) - w / 2, y, w, h, { fill: f.tone(t).fill, stroke: t, r: 4 }); }
  };
  const axis = (y, first) => { f.line([X(0) - 36, y], [X(4) + 36, y], { stroke: "ink3" }); for (let v = 0; v < 5; v++) f.text(X(v), y + 16, "$" + (first + v) + "$", { anchor: "middle" }); };
  const steps = (y, cols) => { for (const v of cols) f.arrow([X(v) + 8, y + h], [X(v + 1) - 8, y + gap], { tone: "secret", gap: 2 }); };
  const panel = (y, head, top, bottom, mark, first, note) => {
    f.panel(8, y, 624, 220); f.head(24, y + 20, head);
    row(y + 48, top, "key $s = 0$", mark); row(y + 48 + gap, bottom, "key $s = 1$", mark);
    axis(y + 160, first); f.note(24, y + 202, note);
  };
  panel(8, "Uniform share: $s - r \\bmod 5$", [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [], 0, "blind to the key, and as long as the modulus");
  steps(56, [0, 1, 2, 3]);
  f.arrow([X(4) + w / 2, 76], [X(0) - w / 2, 138], { via: [[604, 76], [604, 47], [176, 47], [176, 138]], tone: "secret", dash: true });
  f.note(440, 30, "the last value wraps round", { tone: "secret", anchor: "middle" });
  panel(240, "Short share: $s - r$ with $r$ in $0, \\dots, 3$", [0, 1, 2, 3], [1, 2, 3, 4], [], -3, "short, and the two end values show the key");
  for (const [v, y] of [[0, 288], [4, 288 + gap]]) f.rect(X(v) - w / 2, y, w, h, { fill: f.tone("public").fill, stroke: "public", r: 4, sw: 2 });
  steps(288, [0, 1, 2, 3]);
});
