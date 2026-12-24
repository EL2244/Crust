import Graupel.Proof.GLawGLStepNumDefs
import Graupel.Proof.GLawGLStepRM

open Finset

namespace Mldsa.LawG.Lb.LNumP
open Mldsa.LawG.Lb.LStepP

set_option maxHeartbeats 1600000 in
theorem P2u_le {θ t ρ2 qb f1 f2 : ℝ}
    (h1 : Real.exp (((θ + t) ^ 2 - θ ^ 2) * qb / 2 + (θ + t) ^ 2 * qb / 2) ≤ f1)
    (h2 : Real.exp (t * (θ * (1 - ρ2) * qb) + max ((θ - t) ^ 2 - θ ^ 2) 0 * qb / 2 +
      (θ - t) ^ 2 * qb / 2) ≤ f2) : P2u θ t ρ2 qb ≤ P2b t f1 f2 := by
  unfold P2u P2b
  gcongr

end Mldsa.LawG.Lb.LNumP
