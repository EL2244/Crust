import Ml87.Glaze.Groups.Proof.Figures.Row166Tables
import Ml87.Glaze.Groups.Proof.Figures.Row166Parts
import Ml87.Glaze.Groups.Proof.Figures.Row166Sizes
/-! # Row 166: all checks -/
namespace Glaze.Game.Joined.Qty.Row166

theorem row : ∀ L ∈ lines, L.number = 166 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1979910365 + 1774540869 + 758133454 + 15 : ℕ) (3 ^ 16)) (mkRat (181467492 + 115879846 + 11663656 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 166 choice t₀ t₁ t₂ sizes ![1979910365, 1774540869, 758133454] ![181467492, 115879846, 11663656] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row166
