import Graupel.Proof.First.Mean.Base
open Common
noncomputable section
namespace Moulin.Base.Four.Base
open Classical Finset Function
open scoped ENNReal
variable {Q' ι β γ : Type}

theorem mean_each_succ' {n : ℕ} (P : Fin (n + 1) → PMF β) (g : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (each (n + 1) P) g = mean (P 0) fun b => mean (each n fun i => P i.succ) fun w => g (Fin.cons b w) := by
  show mean ((P 0).bind fun b => (each n fun i => P i.succ).bind fun w => PMF.pure (Fin.cons b w : Fin (n + 1) → β)) g = _
  simp only [mean_bind'', mean_pure'']
theorem mean_each_prod {n : ℕ} (P : Fin n → PMF β) (g : Fin n → β → ℝ≥0∞) :
    mean (each n P) (fun v => ∏ i, g i (v i)) = ∏ i, mean (P i) (g i) := by
  induction n with
  | zero => show mean (PMF.pure Fin.elim0) _ = _; simp
  | succ n ih =>
    rw [mean_each_succ', Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul', ih fun i => P i.succ]
    rw [show (fun b => g 0 b * ∏ i : Fin n, mean (P i.succ) (g i.succ)) =
      fun b => (∏ i : Fin n, mean (P i.succ) (g i.succ)) * g 0 b from funext fun b => mul_comm _ _, mean_mul', mul_comm]

end Moulin.Base.Four.Base
