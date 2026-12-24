import Ml87.Glaze.Groups.Proof.Figures.Row164Tables
import Ml87.Glaze.Groups.Proof.Figures.Row164Parts
import Ml87.Glaze.Groups.Proof.Figures.Row164Sizes
/-! # Row 164: all checks -/
namespace Glaze.Game.Joined.Qty.Row164

theorem row : ∀ L ∈ lines, L.number = 164 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (5162679311 + 5285668420 + 5422751633 + 15 : ℕ) (3 ^ 16)) (mkRat (220958644 + 145366574 + 15822331 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 164 choice t₀ t₁ t₂ sizes ![5162679311, 5285668420, 5422751633] ![220958644, 145366574, 15822331] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row164
