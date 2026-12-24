import Ml87.Glaze.Joined.Proof.Figures.Row221Tables
import Ml87.Glaze.Joined.Proof.Figures.Row221Parts
import Ml87.Glaze.Joined.Proof.Figures.Row221Sizes
/-! # Row 221: all checks -/
namespace Glaze.Game.Joined.Qty.Row221

theorem row : ∀ L ∈ lines, L.number = 221 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2413117371 + 2223058214 + 1125103676 + 15 : ℕ) (3 ^ 16)) (mkRat (182608297 + 116742356 + 11778725 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 221 choice t₀ t₁ t₂ sizes ![2413117371, 2223058214, 1125103676] ![182608297, 116742356, 11778725] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row221
