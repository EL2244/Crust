import Ml87.Glaze.Common.Tools.StatDist
-- A part of `Common.Tools.StatDist` that the copy in `Ml87/Glaze/Common` leaves out, with no constant changed.
/-! # The excess as a sum -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type}
/-- Twice the distance is the sum of the absolute differences of masses. -/
theorem two_mul_excess (p p' : PMF β) : 2 * excess p p' = ∑' x, (p x - p' x + (p' x - p x)) := by
  rw [ENNReal.tsum_add, two_mul]; congr 1; exact excess_comm p p'
end Common
