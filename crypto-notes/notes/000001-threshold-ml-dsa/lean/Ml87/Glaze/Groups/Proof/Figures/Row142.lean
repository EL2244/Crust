import Ml87.Glaze.Groups.Proof.Figures.Row142Tables
import Ml87.Glaze.Groups.Proof.Figures.Row142Parts
import Ml87.Glaze.Groups.Proof.Figures.Row142Sizes
/-! # Row 142: all checks -/
namespace Glaze.Game.Joined.Qty.Row142

theorem row : ∀ L ∈ lines, L.number = 142 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (3083633321 + 2938508457 + 1846972591 + 15 : ℕ) (3 ^ 16)) (mkRat (181803408 + 116146358 + 11698881 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 142 choice t₀ t₁ t₂ sizes ![3083633321, 2938508457, 1846972591] ![181803408, 116146358, 11698881] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row142
