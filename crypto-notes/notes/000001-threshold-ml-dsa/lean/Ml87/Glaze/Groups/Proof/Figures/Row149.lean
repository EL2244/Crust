import Ml87.Glaze.Groups.Proof.Figures.Row149Tables
import Ml87.Glaze.Groups.Proof.Figures.Row149Parts
import Ml87.Glaze.Groups.Proof.Figures.Row149Sizes
/-! # Row 149: all checks -/
namespace Glaze.Game.Joined.Qty.Row149

theorem row : ∀ L ∈ lines, L.number = 149 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1795508921 + 1587709733 + 625652140 + 15 : ℕ) (3 ^ 16)) (mkRat (183907385 + 117702411 + 11905423 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 149 choice t₀ t₁ t₂ sizes ![1795508921, 1587709733, 625652140] ![183907385, 117702411, 11905423] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row149
