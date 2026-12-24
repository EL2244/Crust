import Sylvanite.Spec.Lemmas.Math.Quantum.PhysAlgMore
import Sylvanite.Proof.Math.Quantum.Alg
/-! A mixed query depends on the second oracle only on `D₂`. -/
open Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q Q₂ Y β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg Q} {D₂ : Finset Q₂} {A : Matrix M.W M.W ℂ}

/-- A mixed query depends on the second oracle only on `D₂`. -/
theorem Mixed.q_congr (m : Mixed R M R₂ D₂) {H H'} (h : ∀ c ∈ D₂, H c = H' c) : m.q H = m.q H' := by
  have h₁ := m.same H H'
  have h₂ : (m.q H).σ = (m.q H').σ :=
    funext fun G => Equiv.ext fun w => m.reads G H H' w fun c e => h c (m.dom w c e)
  generalize m.q H = a at *
  generalize m.q H' = b at *
  cases a; cases b; cases h₁; cases h₂; rfl

end Sylvanite.Quantum
