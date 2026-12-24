import Ml87.Glaze.Groups.Proof.Figures.Row151Tables
import Ml87.Glaze.Groups.Proof.Figures.Row151Parts
import Ml87.Glaze.Groups.Proof.Figures.Row151Sizes
/-! # Row 151: all checks -/
namespace Glaze.Game.Joined.Qty.Row151

theorem row : ∀ L ∈ lines, L.number = 151 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2126340992 + 1924551224 + 872183511 + 15 : ℕ) (3 ^ 16)) (mkRat (176444937 + 112216870 + 11172084 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 151 choice t₀ t₁ t₂ sizes ![2126340992, 1924551224, 872183511] ![176444937, 112216870, 11172084] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row151
