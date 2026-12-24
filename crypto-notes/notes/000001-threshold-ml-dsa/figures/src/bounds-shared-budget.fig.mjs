import { figure } from "./kit.mjs";

export default figure({ alt: "At 17 of 25 the attacker runs a clone of its 16 corrupt parties beside each of the nine honest parties, and the nine worlds fill one budget, a ninth each. Clones of one honest party started from one backup fill it without end." }, (f) => {
  const X = 20, W = 600, x0 = X + 18, w = (W - 36) / 9;

  // Nine worlds over one bar.
  let y = 14;
  f.panel(X, y, W, 246);
  f.head(x0, y + 24, "Nine honest parties, one coalition cloned nine times", { size: 16 });
  for (let k = 0; k < 9; k++) { const cx = x0 + w * (k + 0.5);
    f.rect(cx - w / 2 + 4, y + 46, w - 8, 92, { stroke: "ink3", dash: "4 3", r: 9 });
    f.party(cx, y + 69, String(k + 1), { r: 15 });
    f.party(cx, y + 112, "16", { r: 17, corrupt: true });
    f.arrow([cx, y + 140], [cx, y + 164], { tone: "budget" });
    f.rect(x0 + w * k, y + 168, w, 26, { fill: f.tone("budget").fill, stroke: "budget", r: 0 }); }
  for (let k = 0; k < 9; k++) f.text(x0 + w * (k + 0.5), y + 181, "$Q/9$", { anchor: "middle", size: 14, color: f.tone("budget").text });
  f.brace([x0, y + 199], [x0 + 9 * w, y + 199], "$Q$ responses give the key");

  // Clones of one party.
  y = 276;
  f.panel(X, y, W, 226);
  f.head(x0, y + 24, "One honest party, restored from one backup many times", { size: 16 });
  const disk = f.value(x0 + 50, y + 92, "backup", "secret");
  const n = 6, x1 = x0 + 2 * w;
  for (let k = 0; k < n; k++) { const cx = x1 + w * (k + 0.5);
    f.rect(cx - w / 2 + 4, y + 46, w - 8, 92, { stroke: "ink3", dash: "4 3", r: 9 });
    f.party(cx, y + 69, "1", { r: 15 });
    f.party(cx, y + 112, "16", { r: 17, corrupt: true });
    f.arrow([cx, y + 140], [cx, y + 164], { tone: "budget" });
    f.rect(x1 + w * k, y + 168, w, 26, { fill: f.tone("budget").fill, stroke: "budget", r: 0 }); }
  f.arrow(disk.right, [x1 + 2, disk.cy]);
  f.text(x1 + w * (n + 0.5), y + 92, "…", { anchor: "middle", size: 22 });
  f.arrow([x1 + w * n + 6, y + 181], [x0 + 9 * w, y + 181], { tone: "budget", dash: "4 3" });
  f.note(x1, y + 211, "each counter starts afresh, and the sum has no end");
});
