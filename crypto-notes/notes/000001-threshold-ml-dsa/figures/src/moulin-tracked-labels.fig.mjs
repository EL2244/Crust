import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A party's labels lie on a line with a secret slope. A true reject reveals the point at 0 and a true accept the point at 1, which decrypts the response. After a lie the masked verdict is random, and the revealed point gives neither label." }, (f) => {
  const cases = [
    { head: "true reject", b: 0, sub: T`$\hat{b} = 0$`, out: "response stays encrypted", ok: false },
    { head: "true accept", b: 1, sub: T`$\hat{b} = 1$`, out: "response decrypts", ok: true },
    { head: "after a lie", b: 2.45, sub: T`$\hat{b}$ is uniform`, out: "response stays encrypted", ok: false },
  ];
  const W = 192, gap = 12, top = 14, H = 300;
  cases.forEach((c, k) => {
    const x = 20 + k * (W + gap), x0 = x + 40, dx = 50, y0 = top + 206, slope = -44, X = (b) => x0 + dx * b, Y = (b) => y0 + slope * b - 18;
    f.panel(x, top, W, H);
    f.head(x + W / 2, top + 24, c.head, { anchor: "middle" });
    f.note(x + W / 2, top + 50, c.sub, { anchor: "middle" });
    f.line([x + 18, y0 + 12], [x + W - 14, y0 + 12], { stroke: "ink3" });
    for (const b of [0, 1]) { f.line([X(b), y0 + 8], [X(b), y0 + 16], { stroke: "ink3" }); f.note(X(b), y0 + 30, String(b), { anchor: "middle" }); }
    if (c.b > 1) { f.line([X(c.b), y0 + 8], [X(c.b), y0 + 16], { stroke: "ink" }); f.note(X(c.b), y0 + 30, T`$\hat{b}$`, { anchor: "middle" }); }
    f.line([X(-0.35), Y(-0.35)], [X(2.75), Y(2.75)], { stroke: "secret", dash: "4 4", sw: 1.6 });
    for (const b of [0, 1]) if (b !== c.b) f.circle(X(b), Y(b), 5.5, { fill: "secret" });
    f.circle(X(c.b), Y(c.b), 8, { fill: "bg", stroke: "public", sw: 3.2 });
    f.note(X(0) - 8, Y(0) - 25, T`$K_i$`, { anchor: "middle" });
    f.note(X(1) - 22, Y(1) - 22, T`$K_i + \Delta_i$`, { anchor: "middle" });
    f.value(x + W / 2, top + H - 30, T`$\mathbf{z}^{(i)}$`, c.ok ? "public" : "encrypted", { size: SIZE.small });
  });
  f.legend(20, top + H + 12, 600, [["public", "the coordinator learns this point"], ["secret", T`line of slope $\Delta_i$, known to party $i$`]]);
});
