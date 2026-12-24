import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A log that forks into two messages after the dealing; six of seven members echo the first and three the second, so members act on the first alone." }, (f) => {
  f.panel(20, 14, 600, 262);
  const o = f.value(72, 138, "OPEN", "public", { size: 14, w: 76 });
  const d = f.value(160, 138, "DEAL", "public", { size: 14, w: 76 });
  f.arrow(o.right, d.left, { gap: 1 });
  const a = f.value(305, 72, "MSG: pay Alice", "public", { size: 14, w: 150 });
  const b = f.value(305, 204, "MSG: pay Bob", "public", { size: 14, w: 150 });
  f.arrow(d.right, a.left, { via: [[200, 138], [200, 72]] });
  f.arrow(d.right, b.left, { via: [[200, 138], [200, 204]] });
  const row = (y, ids, corrupt) => { let x = 412; for (const s of ids) { f.party(x, y, s, { r: 15, size: 14 }); x += 34; } for (const s of corrupt) { f.party(x, y, s, { r: 15, size: 14, corrupt: true }); x += 34; } return x; };
  row(72, ["1", "2", "3", "4"], ["6", "7"]);
  row(204, ["5"], ["6", "7"]);
  f.text(397, 102, "6 echoes, at least $T = 5$: members act", { size: 14, v: "top", width: 216 });
  f.text(397, 234, "3 echoes: no honest member acts", { size: 14, v: "top", width: 216 });
});
