import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Three parties hold three pieces, each piece known to two of them. The dealer adds the indices of pieces A and B in the clear, and the two signers know the index of piece C. One binary addition on masked carries gives the top bits, which open, while the low bits stay hidden." }, (f) => {
  const D = f.party(320, 34, "$D$"), E1 = f.party(110, 170, "$E_1$"), E2 = f.party(530, 170, "$E_2$");
  f.note(D.r + 10, D.cy, "dealer"); f.note(E1.cx, E1.b + 16, "signer", { anchor: "middle" }); f.note(E2.cx, E2.b + 16, "signer", { anchor: "middle" });
  f.line([D.l - 2, D.cy + 12], [E1.r - 2, E1.t + 2]); f.line([D.r + 2, D.cy + 12], [E2.l + 2, E2.t + 2]); f.line([E1.r + 4, E1.cy], [E2.l - 4, E2.cy]);
  f.value(212, 100, "$X_A$", "shared"); f.value(428, 100, "$X_B$", "shared"); f.value(320, 170, "$X_C$", "shared");
  const x0 = 200, w = 38, n = 11, top = 3;
  const row = (y, role, bits, from = 0, to = n) => { for (let i = from; i < to; i++) { const t = f.tone(typeof role === "function" ? role(i) : role); f.rect(x0 + i*w, y, w - 4, 30, { r: 4, fill: t.fill, stroke: t.line, sw: 1.3 }); if (bits[i] !== " ") f.text(x0 + i*w + (w - 4)/2, y + 15, bits[i], { anchor: "middle" }); } };
  const name = (y, s) => f.text(x0 - 12, y + 15, s, { anchor: "end" });
  name(242, "carries, masked"); row(242, "shared", "???????????", 0, n - 1);
  name(280, T`$I_A + I_B$, at $D$`); row(280, "secret", "01101001110");
  name(318, T`$I_C + 1$, at $E_1, E_2$`); row(318, "secret", "00111010011");
  f.line([x0 - 4, 356], [x0 + n*w, 356]);
  name(364, "sum"); row(364, "public", "101        ", 0, top);
  f.brace([x0, 402], [x0 + top*w - 4, 402], T`$\mathbf{g}$ opens`);
  f.brace([x0 + top*w, 402], [x0 + n*w - 4, 402], "only carries move: 4 bits sent per place");
});
