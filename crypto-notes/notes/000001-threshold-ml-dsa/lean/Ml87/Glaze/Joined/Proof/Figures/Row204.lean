import Ml87.Glaze.Joined.Proof.Figures.Row204Tables
import Ml87.Glaze.Joined.Proof.Figures.Row204Parts
import Ml87.Glaze.Joined.Proof.Figures.Row204Sizes
/-! # Row 204: all checks -/
namespace Glaze.Game.Joined.Qty.Row204

theorem row : ∀ L ∈ lines, L.number = 204 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (5233378031 + 5361884683 + 5488712410 + 15 : ℕ) (3 ^ 16)) (mkRat (176297236 + 112109273 + 11158526 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 204 choice t₀ t₁ t₂ sizes ![5233378031, 5361884683, 5488712410] ![176297236, 112109273, 11158526] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row204
