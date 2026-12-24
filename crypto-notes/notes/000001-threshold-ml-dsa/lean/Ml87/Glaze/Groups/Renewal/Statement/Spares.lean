import Ml87.Glaze.Groups.Renewal.Statement.Shifts
/-! # The printed classes for spare places -/
namespace Glaze.Game.Joined.Renewal

/-- The printed classes for spare places: `N`, the variances and `2²⁴ γ₂₂, 2²⁴ γ₃₂, 2²⁴ γ₃₃`. -/
def spares : List (ℕ × List ℚ × ℚ × ℚ × ℚ) := [(26, [126.3, 213.3, 1004, 2268, 3042, 15210, 10140, 4346, 1087, 24.15], 81374, 4806, 6336),
  (28, [2497, 272.3, 2178, 6199, 11090, 77620, 77620, 55450, 27730, 1849, 1849, 168.1], 95048, 3104, 5646)]

end Glaze.Game.Joined.Renewal
