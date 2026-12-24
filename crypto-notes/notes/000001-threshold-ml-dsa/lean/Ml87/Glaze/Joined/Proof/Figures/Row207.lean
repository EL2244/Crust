import Ml87.Glaze.Joined.Proof.Figures.Row207Tables
import Ml87.Glaze.Joined.Proof.Figures.Row207Parts
import Ml87.Glaze.Joined.Proof.Figures.Row207Sizes
/-! # Row 207: all checks -/
namespace Glaze.Game.Joined.Qty.Row207

theorem row : ∀ L ∈ lines, L.number = 207 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (139386905511 + 280583773927 + 49585268381536 + 15 : ℕ) (3 ^ 16)) (mkRat (272894042 + 203415369 + 34138024 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 207 choice t₀ t₁ t₂ sizes ![139386905511, 280583773927, 49585268381536] ![272894042, 203415369, 34138024] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row207
