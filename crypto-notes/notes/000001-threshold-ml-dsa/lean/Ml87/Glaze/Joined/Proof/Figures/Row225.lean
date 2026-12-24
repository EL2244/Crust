import Ml87.Glaze.Joined.Proof.Figures.Row225Tables
import Ml87.Glaze.Joined.Proof.Figures.Row225Parts
import Ml87.Glaze.Joined.Proof.Figures.Row225Sizes
/-! # Row 225: all checks -/
namespace Glaze.Game.Joined.Qty.Row225

theorem row : ∀ L ∈ lines, L.number = 225 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1247779724 + 1047697021 + 306873645 + 15 : ℕ) (3 ^ 16)) (mkRat (150339343 + 93265930 + 8754098 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 225 choice t₀ t₁ t₂ sizes ![1247779724, 1047697021, 306873645] ![150339343, 93265930, 8754098] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row225
