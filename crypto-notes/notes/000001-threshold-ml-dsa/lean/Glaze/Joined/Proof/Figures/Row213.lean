import Glaze.Joined.Proof.Figures.Row213Tables
import Glaze.Joined.Proof.Figures.Row213Parts
import Glaze.Joined.Proof.Figures.Row213Sizes
/-! # Row 213: all checks -/
namespace Glaze.Game.Joined.Qty.Row213

theorem row : ∀ L ∈ lines, L.number = 213 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1428240363 + 1223350175 + 400993544 + 15 : ℕ) (3 ^ 16)) (mkRat (8789992497 + 9668587204 + 16402027817 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 213 choice t₀ t₁ t₂ sizes ![1428240363, 1223350175, 400993544] ![8789992497, 9668587204, 16402027817] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row213
