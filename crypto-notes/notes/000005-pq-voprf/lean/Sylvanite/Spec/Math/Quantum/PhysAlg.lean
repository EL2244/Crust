import Sylvanite.Spec.Lemmas.Math.Quantum.PhysAlg
/-! The matrix `A ⊗ 1` on the register together with the database of the compressed oracle. -/
open Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  {A : Matrix M.W M.W ℂ}
open Classical in
/-- `A ⊗ 1` on the register with the database. -/
noncomputable def onDb (R : Q → Type) (A : Matrix M.W M.W ℂ) : Matrix (Bas R M) (Bas R M) ℂ :=
  Matrix.of fun v w => if v.2 = w.2 then A v.1 w.1 else 0

end Sylvanite.Quantum
