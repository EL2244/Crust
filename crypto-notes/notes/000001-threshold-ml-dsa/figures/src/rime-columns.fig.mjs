import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "FROST mixes two committed nonces by a hashed binding factor. Stamped one-round Rime mixes many committed short columns into each nonce core by small hashed digits, and the stamp that fixes the digits also heads the context string that the verifier hashes." }, (f) => {
  f.panel(20, 14, 600, 96); f.text(36, 38, "FROST", { weight: 600 });
  const a = f.value(183, 74, T`$d$`, "secret"), b = f.value(340, 74, T`$\rho = H(\text{request})$`, "public"), c = f.value(507, 74, T`$e$`, "secret");
  f.text(94, 74, "nonce =", { anchor: "middle" }); f.text((a.r + b.l) / 2, 74, "$+$", { anchor: "middle" }); f.text((b.r + c.l) / 2, 74, T`$\times$`, { anchor: "middle" });
  f.note(604, 38, "wraps mod the group order", { anchor: "end" });

  const y = 150; f.panel(20, y - 22, 600, 378); f.text(36, y + 2, "Stamped one-round Rime", { weight: 600 });
  const K = 4, m = 6, ch = 24, top = y + 186, t = f.tone("secret"), g = f.tone("public");
  const stack = (x, rows, w) => { for (let i = 0; i < rows; i++) f.rect(x, top + (m - rows) * ch / 2 + i * ch + 2, w, ch - 4, { fill: t.fill, stroke: "secret", sw: 1.3, r: 4 }); };
  const mid = top + m * ch / 2, dig = [[1, 0, -2, 1, 0, 2], [0, -1, 1, 2, -2, 0], [-2, 1, 0, 0, 1, -1], [1, 2, -1, 0, -1, 1]];
  f.text(80, mid, "nonces =", { anchor: "middle" });
  f.note(80, mid + 34, "must stay\nshort", { anchor: "middle" }); stack(140, K, 86); f.text(242, mid, "$+$", { anchor: "middle" });
  const dx = 262, dw = 26, dt = top + (m - K) * ch / 2;
  f.rect(dx - 4, dt, m * dw + 8, K * ch, { fill: g.fill, stroke: "public", sw: 1.4, r: 5 });
  dig.forEach((r, i) => r.forEach((v, j) => f.text(dx + dw * (j + 0.5), dt + ch * (i + 0.5), "$" + v + "$", { size: 14, anchor: "middle" })));
  f.text(dx + m * dw + 19, mid, T`$\times$`, { anchor: "middle" }); stack(452, m, 110);
  f.note(183, top + m * ch + 12, "cores", { anchor: "middle" }); f.note(dx + m * dw / 2, top + m * ch + 12, "small digits", { anchor: "middle" }); f.note(507, top + m * ch + 12, "short columns", { anchor: "middle" });
  const st = f.value(196, y + 70, "stamp", "public", { sw: 2.4 }), ms = f.value(340, y + 70, "message", "public"), H = f.step(dx + m * dw / 2, y + 134, "$H$", { w: 60, h: 32 });
  f.note(st.l - 10, st.cy, "batch digest,\ncounter", { anchor: "end" });
  f.arrow(st.bottom, H.left, { via: [[st.cx, H.cy]], tone: "public" }); f.arrow(ms.bottom, H.top, { tone: "public" }); f.arrow(H.bottom, [H.cx, dt], { tone: "public" });
  const v = f.step(520, y + 70, "standard verifier", { tone: "stock", size: 15 });
  f.arrow(st.top, v.top, { via: [[st.cx, y + 30], [v.cx, y + 30]], tone: "public", sw: 2.2 }); f.text(392, y + 30, "heads the context string", { size: 15, weight: 600, tone: "public", anchor: "middle", halo: "panel" });
  f.arrow(ms.right, v.left, { tone: "public" });
});
