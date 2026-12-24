import Ml87.Glaze.Groups.Proof.Figures.Row144Tables
import Ml87.Glaze.Groups.Proof.Figures.Row144Parts
import Ml87.Glaze.Groups.Proof.Figures.Row144Sizes
/-! # Row 144: all checks -/
namespace Glaze.Game.Joined.Qty.Row144

theorem row : ∀ L ∈ lines, L.number = 144 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2870727351 + 2705814446 + 1576217010 + 15 : ℕ) (3 ^ 16)) (mkRat (149895890 + 92938024 + 8715169 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 144 choice t₀ t₁ t₂ sizes ![2870727351, 2705814446, 1576217010] ![149895890, 92938024, 8715169] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row144
