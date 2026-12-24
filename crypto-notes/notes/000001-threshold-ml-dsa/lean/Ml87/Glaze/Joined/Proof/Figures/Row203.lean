import Ml87.Glaze.Joined.Proof.Figures.Row203Tables
import Ml87.Glaze.Joined.Proof.Figures.Row203Parts
import Ml87.Glaze.Joined.Proof.Figures.Row203Sizes
/-! # Row 203: all checks -/
namespace Glaze.Game.Joined.Qty.Row203

theorem row : ∀ L ∈ lines, L.number = 203 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1687885645 + 1479795406 + 554307738 + 15 : ℕ) (3 ^ 16)) (mkRat (183765774 + 117607430 + 11893221 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 203 choice t₀ t₁ t₂ sizes ![1687885645, 1479795406, 554307738] ![183765774, 117607430, 11893221] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row203
