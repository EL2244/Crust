import LowerBounds.Leak.Statement.Reuse
import LowerBounds.Leak.Proof.Engine
/-! # A leak in pairs, from shared bits -/
noncomputable section
namespace LowerBounds.Leak
open Classical Common
open scoped ENNReal

theorem mean_bit (g : ℤ → ℝ≥0∞) : mean (interval 0 1) g = 2⁻¹ * g 0 + 2⁻¹ * g 1 := by
  change mean (PMF.map _ _) _ = _
  rw [mean_map, mean, tsum_fintype]
  simp [Fin.sum_univ_succ]

theorem mean_bits (g : ℤ × ℤ → ℝ≥0∞) : mean bits g = 8⁻¹ * (g (0, 0) + g (0, 1) + g (1, 0) + 2 * g (1, 1) +
    g (1, 2) + g (2, 1) + g (2, 2)) := by
  change mean (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _) _ = _
  simp only [mean_bind, mean_pure, mean_bit]
  have : (8⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp), ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  rw [this]; norm_num; ring

theorem reuseLeaks : ReuseLeaks := by
  have key : ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → a.toReal = b.toReal → a = b := fun h h' => (ENNReal.toReal_eq_toReal_iff' h h').1
  refine ⟨fun u z hu => ?_, ?_, ?_⟩
  · have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ (0 ≠ z ∧ 1 ≠ z ∧ 2 ≠ z ∧ 3 ≠ z) := by omega
    simp only [shownOnce, mean_map, mean_bits, halve]
    rcases hu with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | ⟨a, b, c, d⟩ <;> constructor <;>
      first
      | (simp [a, b, c, d, b.symm, c.symm]; done)
      | (norm_num; done)
      | (norm_num; refine key (by finiteness) (by finiteness) ?_
         simp (disch := finiteness) [ENNReal.toReal_add]; norm_num)
  all_goals
    simp only [shownTwice, mean_bits, halve]
    norm_num
    try (refine key (by finiteness) (by finiteness) ?_; simp; norm_num)

end LowerBounds.Leak
