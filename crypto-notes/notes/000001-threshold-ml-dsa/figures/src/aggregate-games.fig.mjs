import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The proof as a chain of games: extract once, plant the trapdoor at one key, decode, and end in a forgery or in a win of the inner game." }, (f) => {
  const x = 190, w = 320, cx = 372;
  const rows = [
    T`a check accepts a message that key $u$ never signed`,
    T`the outer witness is in hand`,
    T`the trapdoor sits at key $u$`,
  ];
  const ys = [44, 150, 256], b = rows.map((s, i) => f.step(x, ys[i], s, { w, size: 16, tone: i ? "stock" : undefined }));
  const gate = f.gate(x, 362, T`does $\mathsf{D}_i$ decode to a valid signature?`, { w: 340, size: 16 });
  const cost = (from, to, move, price, rung) => {
    f.arrow(from.bottom, to.top); const y = (from.b + to.t) / 2;
    f.text(x + 12, y, move, { size: 15, color: "ink2" });
    if (price) { const t = f.text(cx, y - 10, price, { size: 17 }); f.note(cx, y + 12, rung, { size: 14 }); }
  };
  cost(b[0], b[1], "extract", T`$\varepsilon_{\mathrm{ext}}$, once`, "random oracle");
  cost(b[1], b[2], "plant", T`$2\mathsf{Adv}^{\mathrm{mlwe}}$, for each key`, "rung 3");
  cost(b[2], gate, "decode");

  const yes = f.step(150, 480, "forgery under one standard key", { w: 250, size: 16, tone: "public" });
  const no = f.step(460, 480, "win of the inner game", { w: 250, size: 16, dash: "5 4" });
  f.arrow([150, gate.b], yes.top, { label: "yes" });
  f.arrow(gate.right, no.top, { via: [[460, gate.cy]] });
  f.text(410, gate.cy - 12, "no", { size: 15, anchor: "middle" });
  const end = (bx, price, rung) => { f.text(bx.cx, bx.b + 20, price, { size: 17, anchor: "middle" }); f.note(bx.cx, bx.b + 42, rung, { size: 14, anchor: "middle" }); };
  end(yes, T`$\mathsf{Adv}^{\mathrm{uf}}$, for each key`, "rung 1; a plain list pays it too");
  end(no, T`$\mathsf{Adv}^{\mathrm{in}}$, for each key`, "rung 4b");
});
