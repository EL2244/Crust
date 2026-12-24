import { figure } from "./kit.mjs";
const T = String.raw;

// Co-held seeds at 2 of 3: each pair holds one seed. Parties 1 and 2 sign, and party 2 cheats.
export default figure({ alt: "Three parties stand at the corners of a triangle, and each side carries the seed of that pair. Parties 1 and 2 sign. A solid line joins each seed to the signer that runs it, and a dashed line to the holder that recomputes it. Party 2 signs a false hash for the seed that it shares with party 3, so party 3 publishes that seed, and a judge repeats the computation." }, (f) => {
  f.panel(20, 20, 600, 318);
  const A = [132, 84], B = [508, 84], C = [320, 288];
  const mid = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
  const cut = (p, q, d) => { const L = Math.hypot(q[0] - p[0], q[1] - p[1]); return [p[0] + (q[0] - p[0]) * d / L, p[1] + (q[1] - p[1]) * d / L]; };
  const side = (runner, other, name, dr, dm) => {
    const m = mid(runner, other);
    f.line(cut(runner, m, 26), cut(m, runner, dm), { stroke: "ink", sw: 3 });
    f.line(cut(other, m, 26), cut(m, other, dm), { stroke: "ink2", sw: 1.8, dash: "3 5" });
    return f.value(m[0], m[1], name, "seed", { w: 66, h: 32 });
  };
  side(A, B, T`$k_{12}$`, 0, 38);
  side(A, C, T`$k_{13}$`, 0, 26);
  const k23 = side(B, C, T`$k_{23}$`, 0, 26);
  f.party(A[0], A[1], "1", { r: 19 }); f.party(B[0], B[1], "2", { r: 19, corrupt: true }); f.party(C[0], C[1], "3", { r: 19 });
  f.note(A[0], A[1] - 38, "signs", { anchor: "middle" });
  f.note(B[0], B[1] - 38, "signs, and cheats", { anchor: "middle" });
  f.note(C[0] + 30, C[1] + 12, "does not sign");
  f.line([40, 268], [76, 268], { stroke: "ink", sw: 3 }); f.note(86, 268, "runs");
  f.line([40, 296], [76, 296], { stroke: "ink2", sw: 1.8, dash: "3 5" }); f.note(86, 296, "recomputes");

  const y = 398;
  const a = f.step(118, y, T`2 signed a false hash for $k_{23}$`, { w: 176, h: 62, size: 15, tone: "public" });
  const b = f.step(320, y, T`3 publishes $k_{23}$`, { w: 150, h: 62, size: 15, tone: "seed" });
  const c = f.step(522, y, "a judge repeats the computation", { w: 176, h: 62, size: 15, tone: "public" });
  f.arrow(a.right, b.left); f.arrow(b.right, c.left);
});
