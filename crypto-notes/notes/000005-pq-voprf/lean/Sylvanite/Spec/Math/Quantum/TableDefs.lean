import Sylvanite.Spec.Math.Quantum.AlgDefs
import Sylvanite.Spec.Final.QuantumSim
/-! Slots that hold entries of a finite random table, the table they hold, and the swap of an empty slot with an entry. -/
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q₂ X : Type} {R₂ : Q₂ → Type} {XR : X → Type}
variable {k : ℕ}
variable (XR k) in
/-- `k` slots, each empty or holding an entry. -/
abbrev Slots := Fin k → Option (Σ x, XR x)
noncomputable instance : DecidableEq (Slots XR k) := Classical.decEq _

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (XR x)] [∀ x, Nonempty (XR x)]

/-- The entries in the slots, as a function. -/
noncomputable def Slots.tab (a : Slots XR k) (x : X) : XR x :=
  (((List.ofFn a).filterMap id).dlookup x).getD (Classical.arbitrary _)

/-- Swaps the empty slot `j` with `v`. -/
noncomputable def flipAt (j : Fin k) (v : Option (Σ x, XR x)) : Equiv.Perm (Slots XR k) :=
  open Classical in Function.Involutive.toPerm
    (fun a => Function.update a j (Equiv.swap none v (a j))) fun a => by simp

variable [∀ q, Nonempty (R₂ q)]
instance (q : Q₂ ⊕ X) : Nonempty (SumR R₂ XR q) := by cases q <;> infer_instance

end Sylvanite.Quantum
