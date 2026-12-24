import Glaze.Joined.Proof.Figures.Row214Tables
import Glaze.Joined.Proof.Figures.Row214Parts
import Glaze.Joined.Proof.Figures.Row214Sizes
/-! # Row 214: all checks -/
namespace Glaze.Game.Joined.Qty.Row214

theorem row : ∀ L ∈ lines, L.number = 214 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (994346828 + 808718029 + 200491114 + 15 : ℕ) (3 ^ 16)) (mkRat (127888250891 + 200895651351 + 4819249014889 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 214 choice t₀ t₁ t₂ sizes ![994346828, 808718029, 200491114] ![127888250891, 200895651351, 4819249014889] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row214
