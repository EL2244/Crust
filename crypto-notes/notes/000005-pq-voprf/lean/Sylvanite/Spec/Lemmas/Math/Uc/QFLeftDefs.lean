import Sylvanite.Spec.Math.Quantum.Alg
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Lemmas.Math.Quantum.Online
/-! The answers of a sum of two oracles are finite and nonempty types. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {K Y : Type} {R : K → Type} {R₂ : Y → Type}

variable [DecidableEq K] [DecidableEq Y] [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)]
  [∀ y, Fintype (R₂ y)] [∀ y, Nonempty (R₂ y)]

instance sumFinQFLeftDefs (q : K ⊕ Y) : Fintype (SumR R R₂ q) := by cases q <;> infer_instance
instance sumNeQFLeftDefs (q : K ⊕ Y) : Nonempty (SumR R R₂ q) := by cases q <;> infer_instance

end Sylvanite.Quantum
