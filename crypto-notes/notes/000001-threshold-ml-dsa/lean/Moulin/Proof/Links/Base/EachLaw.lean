import Moulin.Proof.First.Mean.Base
open Common
noncomputable section
namespace Moulin.Base.Engine.Base
open Classical Finset Function
open scoped ENNReal
variable {Q' ι β γ : Type}

theorem each_apply {n : ℕ} (P : Fin n → PMF β) (v : Fin n → β) : each n P v = ∏ i, P i (v i) := by
  induction n with
  | zero => show PMF.pure Fin.elim0 v = _; simp [PMF.pure_apply, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    show ((P 0).bind fun b => (each n fun i => P i.succ).bind fun w => PMF.pure (Fin.cons b w)) v = _
    rw [PMF.bind_apply, tsum_eq_single (v 0) (fun b hb => by
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 (fun w => by
        rw [PMF.pure_apply, if_neg (fun h => hb (by rw [h]; simp))]; simp), mul_zero])]
    rw [PMF.bind_apply, tsum_eq_single (Fin.tail v) (fun w hw => by
      rw [PMF.pure_apply, if_neg (fun h => hw (by rw [h]; rfl)), mul_zero])]
    rw [PMF.pure_apply, if_pos (Fin.cons_self_tail v).symm, mul_one, ih, Fin.prod_univ_succ]
    rfl

theorem mean_each_succ {n : ℕ} (P : Fin (n + 1) → PMF β) (g : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (each (n + 1) P) g = mean (P 0) fun b => mean (each n fun i => P i.succ) fun w => g (Fin.cons b w) := by
  show mean ((P 0).bind fun b => (each n fun i => P i.succ).bind fun w => PMF.pure (Fin.cons b w : Fin (n + 1) → β)) g = _
  simp only [mean_bind, mean_pure]
theorem mean_each_prod {n : ℕ} (P : Fin n → PMF β) (g : Fin n → β → ℝ≥0∞) :
    mean (each n P) (fun v => ∏ i, g i (v i)) = ∏ i, mean (P i) (g i) := by
  induction n with
  | zero => show mean (PMF.pure Fin.elim0) _ = _; simp
  | succ n ih =>
    rw [mean_each_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih fun i => P i.succ]
    rw [show (fun b => g 0 b * ∏ i : Fin n, mean (P i.succ) (g i.succ)) =
      fun b => (∏ i : Fin n, mean (P i.succ) (g i.succ)) * g 0 b from funext fun b => mul_comm _ _, mean_mul, mul_comm]
theorem mean_each_update {n : ℕ} (P : Fin n → PMF β) (i : Fin n) (g : (Fin n → β) → ℝ≥0∞) :
    mean (each n P) g = mean (P i) fun b => mean (each n P) fun v => g (update v i b) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [mean_each_succ]
      simp only [mean_each_succ, Fin.update_cons_zero, mean_const]
    · rw [mean_each_succ]
      simp only [mean_each_succ]
      rw [mean_comm (P j.succ) (P 0)]
      refine congrArg _ (funext fun b => ?_)
      rw [ih (fun k => P k.succ) j]
      refine congrArg _ (funext fun c => ?_)
      refine congrArg _ (funext fun w => ?_)
      rw [← Fin.cons_update]

end Moulin.Base.Engine.Base
