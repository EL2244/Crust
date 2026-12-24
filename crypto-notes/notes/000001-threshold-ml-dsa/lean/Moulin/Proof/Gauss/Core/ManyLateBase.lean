import Common.Tools.Mean
import Moulin.Proof.Gauss.Core.RenyiEach
noncomputable section
namespace Shared.Gauss.Core.Late
open Classical Function Common
open scoped ENNReal
variable {Q α β γ σ τ M : Type} {n h : ℕ}
theorem mean_succ (p : Fin (n + 1) → PMF α) (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) G = mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => G (Fin.cons a w) := by
  simp [each_succ]
theorem mean_each_put (p : Fin n → PMF α) (i : Fin n) (q : PMF α) (G : (Fin n → α) → ℝ≥0∞) :
    mean (each n (update p i q)) G = mean q fun a => mean (each n p) fun v => G (update v i a) := by
  rw [mean_each_update _ i, update_self]
  refine mean_congr _ fun a _ => ?_
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [mean_succ, mean_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.update_cons_zero, mean_const, update_of_ne (Fin.succ_ne_zero _)]
    · rw [update_of_ne (Fin.succ_ne_zero j).symm]
      refine mean_congr _ fun b _ => ?_
      simp only [← Fin.cons_update]
      have : (fun k : Fin n => update p j.succ q k.succ) = update (fun k => p k.succ) j q := by
        funext k; by_cases e : k = j
        · subst e; simp
        · rw [update_of_ne e, update_of_ne ((Fin.succ_injective _).ne e)]
      rw [this]; exact ih _ j (fun w => G (Fin.cons b w))
theorem mean_each_two (p : Fin n → PMF α) (q : Fin n → α → PMF β) (f : Fin n → α → β → γ) (G : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun m => (p m).bind fun a => (q m a).map (f m a)) G =
    mean (each n p) fun a => mean (each n fun m => q m (a m)) fun b => G fun m => f m (a m) (b m) := by
  simp only [each_bind, each_pmf_map, mean_bind, mean_map]
end Shared.Gauss.Core.Late
