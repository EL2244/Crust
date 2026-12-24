import { figure } from "./kit.mjs";
import { matrix } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Seeds by the source of a view's value and by the point at which it opens." }, (f) => {
  const soft = { soft: true };
  const m = matrix(f, { x: 20, y: 18, w: 600, rowHead: 132, colTitle: "How many shares open a view?", rowTitle: "Source",
    cols: [["low", T`$f + 1$`], ["high", T`$N - f$, a quorum`]],
    rows: [["alg", "exact algebra, any view"], ["noisy", "noisy algebra, any view"], ["keys", "many PRF keys, any view"], ["stock", "a supply of prepared views"], ["own", "each party's own key"]],
    cells: { "alg|high": { chips: [["threshold BLS", "classical"], ["post-quantum?", "open"]] },
      "noisy|low": { chips: [["noisy lattice PRF", "seed", soft], ["lattice DPRFs", "published"]] }, "noisy|high": { chips: [["split seed", "seed", soft], ["checked split seed", "seed", soft], ["votes with proofs", "seed", soft]] },
      "keys|low": { chips: [["replicated keys", "published"], ["stateless signer", "seed"]] }, "keys|high": { chips: [["keys with checked rows", "seed", soft]] },
      "stock|low": { chips: [["HashRand", "published"], ["Silk", "published"], ["low threshold", "seed", soft]] },
      "stock|high": { chips: [["Varve", "seed"], ["public dealing", "seed", soft], ["late binding", "seed", soft]] },
      "own|low": { barred: "public or biased" }, "own|high": { barred: "public or biased" } } });
  f.legend(20, m.b + 12, 600, [["seed", "ours (tinted: an idea)"], ["published", "published"], ["classical", "classical"], ["hatch", "closed by a bound"]]);
});
