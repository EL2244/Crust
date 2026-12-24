import Ml87.Glaze.Groups.Proof.Figures.Row167Tables
import Ml87.Glaze.Groups.Proof.Figures.Row167Parts
import Ml87.Glaze.Groups.Proof.Figures.Row167Sizes
/-! # Row 167: all checks -/
namespace Glaze.Game.Joined.Qty.Row167

theorem row : ∀ L ∈ lines, L.number = 167 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2790170808 + 2622635517 + 1508642404 + 15 : ℕ) (3 ^ 16)) (mkRat (184437106 + 118100989 + 11957588 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 167 choice t₀ t₁ t₂ sizes ![2790170808, 2622635517, 1508642404] ![184437106, 118100989, 11957588] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row167
