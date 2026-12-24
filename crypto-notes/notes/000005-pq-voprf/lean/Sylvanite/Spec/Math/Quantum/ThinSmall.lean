import Sylvanite.Spec.Math.Quantum.ThinMore
import Sylvanite.Spec.QuantumTree
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Math.Quantum.KeyGenAfter
import Sylvanite.Spec.Math.Cost.Law
/-!
The length of the table that an operation looks up, and the property that no operation of a program looks up more than
`m` entries.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Q₂ β Y α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {M : Reg Q} {D₂ : Finset Q₂}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]
/-- The length of the table that an operation looks up. -/
def COp.table : COp β R R₂ M D₂ → ℕ
  | .swap L _ => L.length
  | .ctrl L _ => L.length
  | .oracle L _ => L.length
  | .meas _ L => L.length
  | _ => 0

/-- No operation looks up a table of more than `m` entries. -/
def CProg.Tables (c : CProg β R R₂ M D₂ Y RY α) (m : ℕ) : Prop :=
  c.Cost (Sum.elim (fun o => if o.table ≤ m then 0 else 1) fun _ => 0) 0

end Sylvanite.Quantum
