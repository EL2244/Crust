import Ml87.Glaze.Groups.Proof.Figures.Row140Tables
import Ml87.Glaze.Groups.Proof.Figures.Row140Parts
import Ml87.Glaze.Groups.Proof.Figures.Row140Sizes
/-! # Row 140: all checks -/
namespace Glaze.Game.Joined.Qty.Row140

theorem row : ∀ L ∈ lines, L.number = 140 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (13869617515 + 16287149631 + 45739259966 + 15 : ℕ) (3 ^ 16)) (mkRat (366260928 + 259472356 + 35621657 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 140 choice t₀ t₁ t₂ sizes ![13869617515, 16287149631, 45739259966] ![366260928, 259472356, 35621657] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row140
