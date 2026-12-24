import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A session as a tree of transcripts. A cloned party steps on every branch, the good party tags one branch, and messages on the other branches stay sealed. Below, two quorums of 17 among 25 parties share 9, of which 8 are corrupt." }, (f) => {
  f.panel(20, 16, 600, 268);
  const X = [80, 232, 384, 540], row = [74, 150, 226];
  ["strings", "commit", "message", "respond"].forEach((s, i) => f.note(X[i], 38, s, { anchor: "middle", weight: 600 }));
  const open = (x, y, s) => f.value(x, y, s, "public", { sw: 2.4 }), shut = (x, y, s) => f.value(x, y, s, "encrypted", { dash: "4 3" });
  const t0 = open(X[0], row[1], T`$\tau^0$`), t1 = open(X[1], row[1], T`$\tau^1$`), t2 = open(X[2], row[1], T`$\tau^2$`), t3 = open(X[3], row[1], T`$\mathbf{z}$ on $c$`);
  const a1 = shut(X[1], row[0], T`$\hat\tau^1$`), a2 = shut(X[2], row[2], T`$\tilde\tau^2$`), a3 = shut(X[3], row[2], T`$\mathbf{z}'$ on $c'$`), b2 = shut(X[2], row[0], T`$\hat\tau^2$`);
  [[t0, t1], [t1, t2], [t2, t3]].forEach(([p, q]) => f.arrow(p.right, q.left, { tone: "public", sw: 2.6 }));
  f.arrow(t0.top, a1.left, { dash: true, via: [[t0.cx, a1.cy]] }); f.arrow(a1.right, b2.left, { dash: true });
  f.arrow(t1.bottom, a2.left, { dash: true, via: [[t1.cx, a2.cy]] }); f.arrow(a2.right, a3.left, { dash: true });
  f.note(308, row[1] - 16, "tagged", { anchor: "middle", tone: "public" }); f.note(156, row[1] - 16, "tagged", { anchor: "middle", tone: "public" }); f.note(452, row[1] - 16, "tagged", { anchor: "middle", tone: "public" });
  f.note(446, row[0], "a clone runs here,\nand nothing opens");
  f.note(40, row[2], "a clone, after the\nnonce is fixed");
  f.note(40, 264, "The good party tags one transcript per round.", { weight: 600 });

  const y = 300; f.panel(20, y, 600, 178);
  const dx = 22.5, x0 = 50, line = (cy, hit) => { for (let i = 0; i < 25; i++) { const x = x0 + i * dx, mid = i >= 8 && i < 17;
    if (mid && i < 16) f.party(x, cy, "", { r: 8, corrupt: true });
    else if (i === 16 && hit) { f.circle(x + 3, cy - 4, 8, { fill: "bg", stroke: "secret" }); f.party(x, cy, "", { r: 8, tone: "secret" }); }
    else if (i === 16) f.party(x, cy, "", { r: 8, tone: "public" });
    else f.circle(x, cy, 7.5, { fill: "bg", stroke: "ink3" }); } };
  f.brace([x0 - 9, y + 50], [x0 + 16 * dx + 9, y + 50], "17 tag one transcript", { flip: true });
  line(y + 66, false); f.note(x0 + 17 * dx - 2, y + 42, "it tags once", { tone: "public" });
  line(y + 112, true);
  f.brace([x0 + 8 * dx - 9, y + 128], [x0 + 24 * dx + 9, y + 128], "17 tag another, once that party is cloned");
});
