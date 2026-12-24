import Ml87.Glaze.Groups.Proof.Figures.Row146Tables
import Ml87.Glaze.Groups.Proof.Figures.Row146Parts
import Ml87.Glaze.Groups.Proof.Figures.Row146Sizes
/-! # Row 146: all checks -/
namespace Glaze.Game.Joined.Qty.Row146

theorem row : ∀ L ∈ lines, L.number = 146 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (5704049117 + 5920747829 + 6689868025 + 15 : ℕ) (3 ^ 16)) (mkRat (224435558 + 148005156 + 16213952 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 146 choice t₀ t₁ t₂ sizes ![5704049117, 5920747829, 6689868025] ![224435558, 148005156, 16213952] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row146
