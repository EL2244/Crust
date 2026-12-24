import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Uc.Sylvanite
import Sylvanite.Spec.Lemmas.Math.Final.Kdf
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Spec.Final.RedEarly
/-!
The bound `bindBound` after `qH` hash queries, `u` keys, `qU` calls of upkeep, `qE` evaluations, `qL` loads and `qP`
probes.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Bind
open Nizk Consts Privacy
/-- The bound after `qH` hash queries, `u` keys, `qU` calls of upkeep, `qE` evaluations, `qL` loads and `qP` probes. -/
noncomputable def bindBound (qH u qU qE qL qP : ℕ) : ℝ≥0∞ :=
  let t : ℕ := qH + 2 ^ 41 * (u + qU) + 2 ^ 9 * (qE + qL + qP)
  t / 2 ^ num(level) + t ^ 2 / 2 ^ num(digestBits - 4)

end Sylvanite.Final.Uc.Bind
