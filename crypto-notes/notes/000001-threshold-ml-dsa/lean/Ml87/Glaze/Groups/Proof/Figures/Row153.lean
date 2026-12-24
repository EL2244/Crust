import Ml87.Glaze.Groups.Proof.Figures.Row153Tables
import Ml87.Glaze.Groups.Proof.Figures.Row153Parts
import Ml87.Glaze.Groups.Proof.Figures.Row153Sizes
/-! # Row 153: all checks -/
namespace Glaze.Game.Joined.Qty.Row153

theorem row : ∀ L ∈ lines, L.number = 153 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (3653020980 + 3566881895 + 2647903922 + 15 : ℕ) (3 ^ 16)) (mkRat (227881025 + 150622364 + 16605641 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 153 choice t₀ t₁ t₂ sizes ![3653020980, 3566881895, 2647903922] ![227881025, 150622364, 16605641] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row153
