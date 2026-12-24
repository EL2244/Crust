import Ml87.Glaze.Groups.Proof.Figures.Row162Tables
import Ml87.Glaze.Groups.Proof.Figures.Row162Parts
import Ml87.Glaze.Groups.Proof.Figures.Row162Sizes
/-! # Row 162: all checks -/
namespace Glaze.Game.Joined.Qty.Row162

theorem row : ∀ L ∈ lines, L.number = 162 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1312581387 + 1111035309 + 340848878 + 15 : ℕ) (3 ^ 16)) (mkRat (182353008 + 116545057 + 11752586 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 162 choice t₀ t₁ t₂ sizes ![1312581387, 1111035309, 340848878] ![182353008, 116545057, 11752586] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row162
