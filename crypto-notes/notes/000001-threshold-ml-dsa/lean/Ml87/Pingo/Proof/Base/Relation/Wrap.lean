import Ml87.Pingo.Proof.Base.Coin.Rows
import Ml87.Pingo.Proof.Base.Relation.SoundSpec
-- A copy of `Pingo.Relation.Proof.Wrap`, cut to what is used here.
/-! # The constants of a row, and bounds on them -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

theorem delta_gt : 0.0027076 < delta := by have := Real.log_two_gt_d9; rw [delta]; linarith
theorem delta_pos : 0 < delta := by linarith [delta_gt]
theorem varpi_pos : 0 < varpi := div_pos (by norm_num) delta_pos
theorem dev_eq (r : Row) : dev r = r.Bt * delta / 2 ^ 14 := by rw [dev, varpi]; field_simp
theorem dev_nonneg (r : Row) : 0 ≤ dev r := div_nonneg (Nat.cast_nonneg _) varpi_pos.le

namespace Tuned
variable {r : Row} (h : Tuned r)
include h

theorem half_near : |(r.half : ℝ) - 2 ^ 63 / delta * (dev r ^ 2 / 2)| ≤ 1 / 2 := by
  have e : 2 ^ 63 / delta * (dev r ^ 2 / 2) = 2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta) := by
    have := delta_pos; have := varpi_pos
    rw [dev]; field_simp
  have := abs_sub_round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  rwa [← h.half, Int.cast_natCast, abs_sub_comm, ← e] at this

theorem theta_le : (r.theta : ℝ) ≤ 2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5) := by
  have := Int.floor_le (2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5))
  rwa [← h.theta, Int.cast_natCast] at this

theorem le_theta : (2 : ℤ) ^ 63 ≤ r.theta := by
  rw [h.theta, Int.le_floor, div_mul_eq_mul_div, le_div_iff₀ delta_pos]
  push_cast
  nlinarith [dev_nonneg r]

end Tuned

section Sizes
variable {a b x y : ℤ}
end Sizes

end Pingo.Relation
