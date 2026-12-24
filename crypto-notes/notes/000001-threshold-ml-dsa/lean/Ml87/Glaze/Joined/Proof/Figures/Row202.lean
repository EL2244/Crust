import Ml87.Glaze.Joined.Proof.Figures.Row202Tables
import Ml87.Glaze.Joined.Proof.Figures.Row202Parts
import Ml87.Glaze.Joined.Proof.Figures.Row202Sizes
/-! # Row 202: all checks -/
namespace Glaze.Game.Joined.Qty.Row202

theorem row : ∀ L ∈ lines, L.number = 202 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (3448849257 + 3340513219 + 2348433290 + 15 : ℕ) (3 ^ 16)) (mkRat (220964754 + 145371220 + 15823027 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 202 choice t₀ t₁ t₂ sizes ![3448849257, 3340513219, 2348433290] ![220964754, 145371220, 15823027] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row202
