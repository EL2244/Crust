import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The chain of games. The circuit on the black box equals the online game exactly. For each attempt, an accepted view is replaced by one standard signature with masks that fit, at a cost of 1.75 times epsilon of A, and a rejected view by a uniform failing view, at a cost of one MLWE term. The last game reads no key and is a forger against the standard signer." }, (f) => {
  const g0 = f.step(320, 36, "the circuit on the black box", { w: 340, tone: "shared" });
  const g1 = f.step(320, 122, T`online game: draw $\xi, \mathbf{m}, \mathbf{m}', \mathbf{u}$ at the message`, { w: 420, tone: "shared" });
  f.arrow(g0.bottom, g1.top, { label: "exact" });
  f.panel(20, 164, 600, 238); f.note(34, 182, T`for each of $Q_s$ attempts`, { weight: 600 });
  const a0 = f.value(170, 238, "accepted view", "public", { w: 200 }), r0 = f.value(470, 238, "rejected view", "public", { w: 200 });
  const a1 = f.step(170, 356, "one standard signature,\nwith masks that fit", { w: 232, tone: "stock", size: 15 }), r1 = f.step(470, 356, "a uniform view\nthat fails the test", { w: 232, tone: "stock", size: 15 });
  f.arrow(g1.bottom, a0.top, { via: [[320, 206], [170, 206]] }); f.arrow(g1.bottom, r0.top, { via: [[320, 206], [470, 206]] });
  f.arrow(a0.bottom, a1.top, { label: T`costs $1.75\,\varepsilon(\mathbf{A})$`, sw: 2.2 }); f.arrow(r0.bottom, r1.top, { label: "costs one MLWE term", sw: 2.2, side: "left" });
  const g3 = f.step(320, 462, T`no key is read: a forger against the standard`+"\n"+T`signer, with at most $Q_s$ queries`, { w: 420, tone: "stock", weight: 600, size: 15 });
  f.arrow(a1.bottom, [250, g3.t], { via: [[170, 418], [250, 418]] }); f.arrow(r1.bottom, [390, g3.t], { via: [[470, 418], [390, 418]] });
});
