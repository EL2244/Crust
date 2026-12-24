import Ogive.Main
import Ogive.Figure.Statement
/-! # The figure for three signers -/
namespace Ogive.Main
open Three
set_option exponentiation.threshold 600 in
theorem threeFigure : Three.Figure := fun r hr Γ at' cap 𝒜 c x hx adv => by
  have l : ∀ r ∈ Three.rows, r.lost ≤ 220 := by simp [Three.rows, line]
  have p : (2 : ℝ) ^ (r.lost / 100 : ℝ) ≤ 5 := by
    have a : (r.lost / 100 : ℝ) ≤ 11 / 5 := by have : (r.lost : ℝ) ≤ 220 := by exact_mod_cast l r hr
                                               linarith
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two a).trans (le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num) ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, show (11 / 5 * (5 : ℕ) : ℝ) = (11 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have q : (Γ.Qa : ℝ) / 2 ^ 195 ≤ 2 ^ 70 / 2 ^ 195 := by gcongr; exact_mod_cast cap
  have f : frontTerm (hashes (2 ^ 128) (2 ^ 100)) + (2 ^ 70 / 2 ^ 195 + 1 / 2 ^ 218) ≤ 1 / 2 ^ 124 := by
    unfold frontTerm hashes; push_cast; norm_num
  have := mul_le_mul_of_nonneg_right p (le_trans (by positivity) hx)
  linarith [threeApprovals Γ 𝒜, threeInNumbers r hr Γ at' cap 𝒜 _ _ c x hx adv]
end Ogive.Main
