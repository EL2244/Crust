import Sylvanite.Spec.Lemmas.Math.Quantum.MultiLocal
/-!
The joint register of the program on a list, as the adversary's register times the slots and the list, and its empty
start.
-/
open Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

variable {Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {k : ℕ} {D₂ : Finset Q₂} {M : Reg Q₁}
variable [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁] [∀ q, Fintype (R₁ q)]
  [∀ q, Nonempty (R₁ q)] {K : Type} [LinearOrder K] (κ : M.D ↪ K) (n : ℕ)
/-- The joint register is the adversary's times the slots and the list. -/
def listE : (Reg.listed κ R₁ R₂ D₂ k n).W ≃
    M.W × (Held R₂ D₂ k × SDb (M := M.held R₂ D₂ k) R₁ κ n) := Equiv.prodAssoc _ _ _

/-- Empty slots and the empty list. -/
def listZ : Held R₂ D₂ k × SDb (M := M.held R₂ D₂ k) R₁ κ n :=
  (fun _ => none, ⟨[], .nil, n.zero_le⟩)

end Sylvanite.Quantum
