import Ml87.Glaze.Joined.Proof.Figures.Row205Tables
import Ml87.Glaze.Joined.Proof.Figures.Row205Parts
import Ml87.Glaze.Joined.Proof.Figures.Row205Sizes
/-! # Row 205: all checks -/
namespace Glaze.Game.Joined.Qty.Row205

theorem row : ∀ L ∈ lines, L.number = 205 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1715588121 + 1505722712 + 565738837 + 15 : ℕ) (3 ^ 16)) (mkRat (147898546 + 91509339 + 8537350 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 205 choice t₀ t₁ t₂ sizes ![1715588121, 1505722712, 565738837] ![147898546, 91509339, 8537350] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row205
