import Ml87.Glaze.Groups.Proof.Figures.Row163Tables
import Ml87.Glaze.Groups.Proof.Figures.Row163Parts
import Ml87.Glaze.Groups.Proof.Figures.Row163Sizes
/-! # Row 163: all checks -/
namespace Glaze.Game.Joined.Qty.Row163

theorem row : ∀ L ∈ lines, L.number = 163 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1914136450 + 1707723655 + 709689108 + 15 : ℕ) (3 ^ 16)) (mkRat (184220232 + 117931715 + 11935485 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 163 choice t₀ t₁ t₂ sizes ![1914136450, 1707723655, 709689108] ![184220232, 117931715, 11935485] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row163
