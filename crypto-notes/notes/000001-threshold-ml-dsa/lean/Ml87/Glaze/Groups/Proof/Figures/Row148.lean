import Ml87.Glaze.Groups.Proof.Figures.Row148Tables
import Ml87.Glaze.Groups.Proof.Figures.Row148Parts
import Ml87.Glaze.Groups.Proof.Figures.Row148Sizes
/-! # Row 148: all checks -/
namespace Glaze.Game.Joined.Qty.Row148

theorem row : ∀ L ∈ lines, L.number = 148 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (16285924758 + 19548181167 + 64668507926 + 15 : ℕ) (3 ^ 16)) (mkRat (367238444 + 260263288 + 35779493 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 148 choice t₀ t₁ t₂ sizes ![16285924758, 19548181167, 64668507926] ![367238444, 260263288, 35779493] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row148
