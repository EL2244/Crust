import Ml87.Glaze.Joined.Proof.Figures.Row222Tables
import Ml87.Glaze.Joined.Proof.Figures.Row222Parts
import Ml87.Glaze.Joined.Proof.Figures.Row222Sizes
/-! # Row 222: all checks -/
namespace Glaze.Game.Joined.Qty.Row222

theorem row : ∀ L ∈ lines, L.number = 222 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2842516138 + 2680744970 + 1581745260 + 15 : ℕ) (3 ^ 16)) (mkRat (221332404 + 145648075 + 15863230 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 222 choice t₀ t₁ t₂ sizes ![2842516138, 2680744970, 1581745260] ![221332404, 145648075, 15863230] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row222
