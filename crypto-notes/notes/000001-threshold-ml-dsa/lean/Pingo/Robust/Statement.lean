import Pingo.Robust.Statement.Figures
import Pingo.Robust.Statement.LateRamp
import Pingo.Robust.Statement.Many
import Pingo.Robust.Statement.Image
import Pingo.Robust.Statement.Disputes

/-! # Robust Pingo

The parts of proofs/pingo-robust.md that are new beside Pingo, each stated alone.
* `Attempts`, `Shells`, `Design`: Games 7 to 9 of Theorem 1, with the cut and the audited draw of Game 6, as an ideal game on attempts with turns and audits. On the three rows it ends at
  SelfTargetMSIS of ML-DSA-65 with two hash calls (not the published form with one oracle) and MLWE at the widths 7.2 and 1.475, for a dealt key on a ramp. `Late` and `LateRamp` draw the exponents at a call that the adversary times.
* `Owner`: Lemmas B, O and T (a). `Disputes`: Lemma D. `Responses`: Lemma R and the masks of R1. `Figures`: the arithmetic of Theorem 1, and strikes.
* `Tosses` and `Image`: single steps of Lemmas T (b), T (e) and I, and two moments of the cheaters' turned sum. `Many`: many signer sets, and many records under lasting keys for claims.

**No claim covers Theorem 1 or Theorem 2 as a whole.** There is no game on the messages of the protocol, so Games 1 to 6 are not joined to the game on attempts, and the lemmas are not joined to each
other. Left out are also key generation, Lemma P and the steps on a failed pool, the rest of Lemmas T and I, the thresholds of the nonce tests, the folding with
its changed chain, progress outside the referee, certificates, strikes and the queue, the integer programs, running time, copied state, adaptive corruption and
quantum queries. Theorem 2 (d) is `RobustTables.Events`. -/
