import Sylvanite.Spec.Lemmas.Math.Quantum.Alg
/-! A game compiled to an algorithm on the compressed oracle. -/
open ENNReal Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false

variable {Q Q₂ Y β α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₂] [∀ q, Nonempty (R₂ q)] {M : Reg Q}
  {D₂ : Finset Q₂}
/-- The algorithm for a game with further calls `Y`; `none` is an abort. -/
noncomputable def alg (c : Comp (((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => β) RY) α) (L : Log Q R) :
    CProg β R R₂ M D₂ Y RY (Option (α × Log Q R)) := c.simE compile L

variable {M : Reg (Q ⊕ Q₂)}

noncomputable def alg₁ (c : Comp (((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => β) RY) α) (L : Log Q R) :
    CProg β R R₂ M.left M.D.toRight Y RY (Option (α × Log Q R)) := c.simE compile₁ L

end Sylvanite.Quantum
