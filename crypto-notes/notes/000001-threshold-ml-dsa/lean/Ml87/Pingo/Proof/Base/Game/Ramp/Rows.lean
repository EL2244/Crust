import Ml87.Pingo.Statement.Base.Keys
-- A copy of `Pingo.Game.Ramp.Rows`, cut to what is used here.
/-! The spread on a ramp, as the inverse of a fraction. -/
noncomputable section
namespace Pingo.Game.Ramp
open Finset Common Pingo.Ramp Coin

/-- `1/ϱ²` and `1/v₀` as fractions. -/
def precise (H M c v w : ℕ) : ℚ × ℚ := (1 / (H * v) + c ^ 2 / (M * w), 1 / v + c / w)
theorem spread_cast (H M c v w : ℕ) : spread H M c v w = ((precise H M c v w).1⁻¹ : ℚ) := by simp [spread, precise]

end Pingo.Game.Ramp
