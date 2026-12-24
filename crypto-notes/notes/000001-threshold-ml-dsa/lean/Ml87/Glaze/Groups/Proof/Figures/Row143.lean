import Ml87.Glaze.Groups.Proof.Figures.Row143Tables
import Ml87.Glaze.Groups.Proof.Figures.Row143Parts
import Ml87.Glaze.Groups.Proof.Figures.Row143Sizes
/-! # Row 143: all checks -/
namespace Glaze.Game.Joined.Qty.Row143

theorem row : ∀ L ∈ lines, L.number = 143 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1915716033 + 1709330580 + 710858504 + 15 : ℕ) (3 ^ 16)) (mkRat (184306047 + 117994663 + 11943870 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 143 choice t₀ t₁ t₂ sizes ![1915716033, 1709330580, 710858504] ![184306047, 117994663, 11943870] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row143
