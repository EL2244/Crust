import Sylvanite.Spec.Math.Quantum.TableDefs
import Sylvanite.Spec.Math.Quantum.ThinMore
/-! The table of the left oracle as a table of its sum with a random table. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q₂ X : Type} {R₂ : Q₂ → Type} {XR : X → Type} [Fintype X] [DecidableEq X] [∀ x, Fintype (XR x)]
  [∀ x, Nonempty (XR x)] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
instance (q : Q₂ ⊕ X) : Fintype (SumR R₂ XR q) := by cases q <;> infer_instance

/-- The table of the left oracle. -/
def onLeftLog (L : Log Q₂ R₂) : Log (Q₂ ⊕ X) (SumR R₂ XR) := L.map fun e => ⟨.inl e.1, e.2⟩

end Sylvanite.Quantum
