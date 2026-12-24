import Ml87.Glaze.Groups.Proof.Figures.Row145Tables
import Ml87.Glaze.Groups.Proof.Figures.Row145Parts
import Ml87.Glaze.Groups.Proof.Figures.Row145Sizes
/-! # Row 145: all checks -/
namespace Glaze.Game.Joined.Qty.Row145

theorem row : ∀ L ∈ lines, L.number = 145 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (689117660 + 531973519 + 102820989 + 15 : ℕ) (3 ^ 16)) (mkRat (141883820 + 87189006 + 8017247 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 145 choice t₀ t₁ t₂ sizes ![689117660, 531973519, 102820989] ![141883820, 87189006, 8017247] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row145
