import Sylvanite.Spec.Math.Quantum.PrfFamily
import Sylvanite.Spec.Math.Quantum.KeyGenAfter
/-! Experiments on one of the keys of the keys phase, and the reduction that runs them on a given public key. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey) {M : Reg (Q₂ C N)}

noncomputable instance decTQ : DecidableEq (Bytes ⊕ (C.seeding N).Q) := Classical.decEq _
noncomputable instance (q : Bytes ⊕ (C.seeding N).Q) : Fintype ((C.seeding N).BR Bytes Block q) := by
  cases q <;> infer_instance
instance (q : Bytes ⊕ (C.seeding N).Q) : Nonempty ((C.seeding N).BR Bytes Block q) := by
  cases q <;> infer_instance

variable (C N u M) in
/-- An experiment on key number `n` of a list, with calls for the symbols of that key. -/
abbrev Family := List (Made C N) → Fin u → Exp (R₂ C N) M (C.suite N).SymQ fun _ => P.F

/-- The reduction: it receives a public key, gives it a uniform number, makes the other keys and
runs the experiment. -/
noncomputable def Family.after (F : Family C N (u + 1) M) :
    (C.seeding N).TAfter Block ((into C N).reg M) :=
  fun k => (into C N).exp (among (mk₂ T) F (blank T d k))

end Sylvanite.Final.QPrf
