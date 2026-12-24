import Sylvanite.Spec.Lemmas.Math.Final.ClientClosed
import Sylvanite.Spec.Math.Uc.Inst
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Math.Final.LawsLast
/-! `ClientCores`: the closedness condition on the cores of the client games. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Final.Setting C N)

/-- The cores of the client games. -/
abbrev ClientCores (b : ℕ) : Prop :=
  Closed (Rom Bytes Block) T.β.lower T.sch T.sim (fun _ _ => pure true) (2 ^ 10) (2 ^ 38) (2 ^ 8) (2 ^ 16)
    (2 ^ b)⁻¹ (fun n => 2 * n / 2 ^ num(level) + (n : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 5))
    fun n => 2 * (n + 7 : ℕ) ^ 2 / 2 ^ num(digestBits)

end Sylvanite.Final.Uc
