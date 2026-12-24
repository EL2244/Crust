import { figure, OBSTACLE as O } from "./kit.mjs";
import { flow } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Helpers prepare several attempts on each polynomial and send the coordinator one masked point each. After the message the signers open the high bits, then both masked responses, test them in public, and send the mask under seeds that open only if all reported values are true." }, (f) => {
  const d = flow(f, { x: 20, y: 12, w: 600, right: "parties", rows: [
    { phase: T`batch` },
    { party: T`helpers round $\kappa$ attempts per polynomial, then check`, gate: true, hard: O.rounding, role: "shared" },
    { send: T`point less streams shared with the signers`, dir: "up", role: "shared", round: false },
    { message: T`message arrives, $T$ signers remain` },
    { send: T`share of $\mathbf{w}_1$`, dir: "up", role: "public" },
    { send: T`the sum, which fixes $c$`, dir: "down", role: "public" },
    { send: T`shares of $\psi$ and $\psi'$`, dir: "up", role: "public" },
    { send: T`both sums`, dir: "down", role: "public" },
    { party: T`public test on the reported values`, gate: true, hard: O.reject, role: "public" },
    { send: T`share of $\mathbf{m}$ under seed $g_i$, and locks`, dir: "up", role: "secret" },
    { coord: T`$g_i + \langle K_i, V - V^\ast\rangle$`, gate: true, w: 230 },
  ] });
  f.legend(20, d.b + 8, 600, [["shared", "shared"], ["public", "opened"], ["secret", "one party's secret"], [O.rounding, "rounding"], [O.reject, "rejection"]]);
});
