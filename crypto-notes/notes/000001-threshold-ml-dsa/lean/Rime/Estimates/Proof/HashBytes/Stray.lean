import Rime.Estimates.Proof.HashBytes.StrayBase
noncomputable section
namespace Rime.Estimates.Whole
open Classical Function Shared.Games Common Rime.Estimates.Encoding
open scoped ENNReal
theorem true_of {p : PMF Bool} (h : ∀ b ∈ p.support, b = true) : 1 ≤ p true := by
  rw [← Hop.avg_true]; exact one_le_avg fun b hb => by rw [h b hb]; exact le_rfl
end Rime.Estimates.Whole
