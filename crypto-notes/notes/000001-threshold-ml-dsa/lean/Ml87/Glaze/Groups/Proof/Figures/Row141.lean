import Ml87.Glaze.Groups.Proof.Figures.Row141Tables
import Ml87.Glaze.Groups.Proof.Figures.Row141Parts
import Ml87.Glaze.Groups.Proof.Figures.Row141Sizes
/-! # Row 141: all checks -/
namespace Glaze.Game.Joined.Qty.Row141

theorem row : ∀ L ∈ lines, L.number = 141 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2077849112 + 1875116233 + 835417611 + 15 : ℕ) (3 ^ 16)) (mkRat (186302490 + 119468305 + 12145015 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 141 choice t₀ t₁ t₂ sizes ![2077849112, 1875116233, 835417611] ![186302490, 119468305, 12145015] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row141
