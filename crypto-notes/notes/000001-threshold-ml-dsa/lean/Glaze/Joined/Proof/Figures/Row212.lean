import Glaze.Joined.Proof.Figures.Row212Tables
import Glaze.Joined.Proof.Figures.Row212Parts
import Glaze.Joined.Proof.Figures.Row212Sizes
/-! # Row 212: all checks -/
namespace Glaze.Game.Joined.Qty.Row212

theorem row : ∀ L ∈ lines, L.number = 212 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1982369694 + 1778628641 + 767112979 + 15 : ℕ) (3 ^ 16)) (mkRat (123772145924 + 194584270003 + 4877674162825 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 212 choice t₀ t₁ t₂ sizes ![1982369694, 1778628641, 767112979] ![123772145924, 194584270003, 4877674162825] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row212
