import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "What the coordinator sees in the summed lock shares. If the report is true and the attempt passed, the lock value is zero, each coordinate sits on one of a few levels, and the unlock strings can be read. If the attempt was rejected, or the report is false, one term is a module-LWE sample and every coordinate looks uniform." }, (f) => {
  let seed = 11; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  const a = f.text(56, 40, T`$\Lambda \;=$`, { size: 19 });
  const t1 = f.text(a.r + 12, 40, T`$\sum_{j \lt 4} P^j\,\mathbf{B}_j\mathbf{g}_j \cdot \delta/P^4$`, { size: 19 });
  const pl = f.text(t1.r + 12, 40, "$+$", { size: 19 });
  const t2 = f.text(pl.r + 12, 40, T`$\mathbf{B}_4\mathbf{g}_4 \cdot (1 - b')/P$`, { size: 19 });
  f.text(t2.r + 16, 40, "mod 1", { size: 17, color: "ink2" });
  f.brace([t1.l, 60], [t1.r, 60], T`zero if the report $v'$ equals $v$`); f.brace([t2.l, 60], [t2.r, 60], T`zero if the test passes at $v'$`);

  const x0 = 166, w = 288, per = 12, parties = 3, cols = per * parties, dx = w / cols, h = 84, levels = 4;
  const sym = Array.from({ length: cols }, () => Math.floor(rnd() * levels));
  const strip = (y, open, head, cond, lam, out, role) => {
    f.panel(20, y - 18, 600, h + 58);
    f.text(34, y + 6, head, { weight: 600, size: 15, v: "top", width: 124 });
    f.text(34, y + h - 14, cond, { size: 15, color: "ink2" });
    f.rect(x0, y, w, h, { fill: "bg", stroke: open ? "public" : "encrypted", sw: 1.3, r: 4 });
    for (let k = 0; k < levels; k++) f.line([x0 + 1, y + h * (k + 0.5) / levels], [x0 + w - 1, y + h * (k + 0.5) / levels], { stroke: open ? "public" : "rule", sw: 1, opacity: open ? 0.45 : 1 });
    for (let i = 1; i < parties; i++) f.line([x0 + i * per * dx, y], [x0 + i * per * dx, y + h], { stroke: "ink3", sw: 1, dash: "3 3" });
    const order = sym.map((_, i) => [rnd(), i]).sort((p, q) => p[0] - q[0]).map((p) => p[1]);
    sym.forEach((s, i) => { const u = open ? (s + 0.5) / levels + (rnd() + rnd() - 1) * 0.028 : 0.05 + 0.9 * (order[i] + rnd()) / cols;
      f.circle(x0 + (i + 0.5) * dx, y + h * (1 - u), 3.1, { fill: open ? "public" : "encrypted" }); });
    ["1", "2", "3"].forEach((p, i) => f.text(x0 + (i + 0.5) * per * dx, y + h + 6, open ? T`$\mathsf{uk}_${p}$` : "?", { anchor: "middle", v: "top", size: 15, tone: open ? "public" : undefined, color: "ink2" }));
    f.text(544, y + 14, lam, { anchor: "middle", size: 15, width: 140 });
    const o = f.value(544, y + h - 22, out, role, { size: 15, w: 116 });
    f.arrow([x0 + w, o.cy], o.left, { tone: open ? "public" : undefined });
  };
  strip(132, true, "true report, accepted", T`$\delta = 0,\ b' = 1$`, T`$\Lambda = 0$`, T`$\mathbf{z}$ opens`, "public");
  strip(288, false, "true report, rejected", T`$\delta = 0,\ b' = 0$`, T`LWE in $\mathbf{g}_4$`, T`$\mathbf{z}$ hidden`, "secret");
  strip(444, false, "false report", T`$\delta = v - v' \ne 0$`, T`LWE in one $\mathbf{g}_j$`, T`$\mathbf{z}$ hidden`, "secret");
});
