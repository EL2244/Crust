import Ml87.Glaze.Joined.Proof.Figures.Row223Tables
import Ml87.Glaze.Joined.Proof.Figures.Row223Parts
import Ml87.Glaze.Joined.Proof.Figures.Row223Sizes
/-! # Row 223: all checks -/
namespace Glaze.Game.Joined.Qty.Row223

theorem row : ∀ L ∈ lines, L.number = 223 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (18039272638 + 21957434363 + 80700130766 + 15 : ℕ) (3 ^ 16)) (mkRat (371662501 + 263866417 + 36494523 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 223 choice t₀ t₁ t₂ sizes ![18039272638, 21957434363, 80700130766] ![371662501, 263866417, 36494523] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row223
