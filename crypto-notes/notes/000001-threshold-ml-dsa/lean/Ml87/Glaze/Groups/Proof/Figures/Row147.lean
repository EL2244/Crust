import Ml87.Glaze.Groups.Proof.Figures.Row147Tables
import Ml87.Glaze.Groups.Proof.Figures.Row147Parts
import Ml87.Glaze.Groups.Proof.Figures.Row147Sizes
/-! # Row 147: all checks -/
namespace Glaze.Game.Joined.Qty.Row147

theorem row : ∀ L ∈ lines, L.number = 147 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (4245760496 + 4231868160 + 3608863349 + 15 : ℕ) (3 ^ 16)) (mkRat (221877187 + 146074992 + 15925148 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 147 choice t₀ t₁ t₂ sizes ![4245760496, 4231868160, 3608863349] ![221877187, 146074992, 15925148] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row147
