import Common.Laws
noncomputable section
namespace Shared.Gauss.Tool.Hyb
open Classical Function Common
open scoped ENNReal
theorem avg_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (φ : α × β → ℝ≥0∞) :
    avg (unif (α × β)) φ = avg (unif α) fun a => avg (unif β) fun b => φ (a, b) := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, ← mul_assoc]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
end Shared.Gauss.Tool.Hyb
