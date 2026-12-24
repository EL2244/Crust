import Sylvanite.Spec.Final.QuantumSim
import Sylvanite.Spec.Lemmas.Math.Oracle.Sim
/-!
Programs commuting with a matrix `K`: asking a commuting operation, calls, coin sampling, and handler simulation with
commuting steps. Also `onLeft` preserves matrix products.
-/
open Matrix
namespace Sylvanite.Quantum
variable {Q X Y : Type} {R : Q → Type} {RX : X → Type} {RY : Y → Type} {M : Reg Q}
namespace Prog.Commutes
variable {K : Matrix M.W M.W ℂ} {α : Type}
theorem askOp {o : Op R M} (h : o.Commutes K) :
    Prog.Commutes K (Comp.ask (Q := Op R M ⊕ Y) (R := SumR OpR RY) (.inl o)) :=
  .op o _ h fun _ => .pure _

theorem askCall (y : Y) :
    Prog.Commutes K (Comp.ask (Q := Op R M ⊕ Y) (R := SumR OpR RY) (.inr y)) :=
  .call y _ fun _ => .pure _

theorem coin (p : PMF α) : Prog.Commutes (R := R) (RY := RY) K (Comp.coin p) :=
  .sample p _ fun _ => .pure _

/-- A program run with a handler whose steps commute with `K` commutes with `K`. -/
theorem sim {σ : Type} {h : ∀ x, σ → Prog R M Y RY (RX x × σ)} (hh : ∀ x s, (h x s).Commutes K)
    (c : Comp X RX α) (s : σ) : Prog.Commutes K (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact .pure _
  | query x k ih => exact (hh x s).bind fun o => ih _ _
  | sample p k ih => exact .sample p _ fun b => ih b s

end Prog.Commutes

theorem onLeft_mul {W Z W' : Type} [Fintype W] [Fintype Z] [DecidableEq Z] [Fintype W']
    (e : W' ≃ W × Z) (A B : Matrix W W ℂ) : onLeft e A * onLeft e B = onLeft e (A * B) := by
  ext v w
  simp only [mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type, onLeft, of_apply,
    Equiv.apply_symm_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hz : (e v).2 = (e w).2
  · simp [hz]
  · have h' : ∀ z, ¬ (z = (e w).2 ∧ (e v).2 = z) := fun z h => hz (h.2.trans h.1)
    simp [hz, ← ite_and, h']

end Sylvanite.Quantum
