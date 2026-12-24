import Glaze.Joined.Proof.Figures.Row211Tables
import Glaze.Joined.Proof.Figures.Row211Parts
import Glaze.Joined.Proof.Figures.Row211Sizes
/-! # Row 211: all checks -/
namespace Glaze.Game.Joined.Qty.Row211

theorem row : ∀ L ∈ lines, L.number = 211 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (21774610990 + 27193033063 + 121329093584 + 15 : ℕ) (3 ^ 16)) (mkRat (1925794381539 + 4382329644201 + 1929039065395085 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 211 choice t₀ t₁ t₂ sizes ![21774610990, 27193033063, 121329093584] ![1925794381539, 4382329644201, 1929039065395085] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row211
