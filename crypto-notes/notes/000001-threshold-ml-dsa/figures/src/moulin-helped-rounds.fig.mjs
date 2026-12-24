import { figure, OBSTACLE as O } from "./kit.mjs";
import { flow } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "The key is loaded, then helpers deposit masked terms and leave. After the message the signers open the commitment, the masked statistic with a masked check on the commitment, a second masked check with private verdicts, and the response under the helpers' cover." }, (f) => {
  const d = flow(f, { x: 20, y: 12, w: 600, right: "parties", rows: [
    { phase: T`batch` },
    { party: T`load the key: open $\mathbf{s} - \hat{\mathbf{s}}$`, role: "public" },
    { party: T`$2f + 1$ parties multiply shares: $\Delta x$, $\mathbf{a}\phi$, $a_j\phi_w$`, role: "shared" },
    { send: "helpers: masked terms, then leave", dir: "up", role: "shared", round: false },
    { message: T`message arrives, $T$ signers remain` },
    { send: T`share of $\mathbf{w}$`, dir: "up", role: "public" },
    { send: T`the sum $\mathbf{w}'$, which fixes $c$`, dir: "down", role: "public" },
    { send: T`shares of $v$ and of $\delta_w - \phi_w$`, dir: "up", role: "public" },
    { send: T`both sums, $v'$ among them`, dir: "down", role: "public" },
    { send: T`shares of $\delta - \phi$ and of each $a_j\delta_w$`, dir: "up", role: "shared" },
    { send: T`$\delta - \phi$, and each verdict less one share`, dir: "down", role: "shared" },
    { party: T`own verdict: is $\mathbf{w}'$ true?`, gate: true, role: "secret" },
    { send: T`share of $\mathbf{z} + \mathbf{a}\delta$`, dir: "up", role: "shared" },
    { coord: T`$\mathbf{z}$ if $\delta = 0$, else noise`, gate: true, hard: O.reject, w: 230 },
  ] });
  f.legend(20, d.b + 8, 600, [["shared", "shared"], ["public", "opened"], ["secret", "one party learns"], [O.reject, "rejection"]]);
});
