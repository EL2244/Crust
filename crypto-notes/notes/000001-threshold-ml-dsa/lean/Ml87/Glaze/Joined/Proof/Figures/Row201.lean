import Ml87.Glaze.Joined.Proof.Figures.Row201Tables
import Ml87.Glaze.Joined.Proof.Figures.Row201Parts
import Ml87.Glaze.Joined.Proof.Figures.Row201Sizes
/-! # Row 201: all checks -/
namespace Glaze.Game.Joined.Qty.Row201

theorem row : ∀ L ∈ lines, L.number = 201 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (16722988182 + 20146420901 + 68528140537 + 15 : ℕ) (3 ^ 16)) (mkRat (372173053 + 264281164 + 36577960 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 201 choice t₀ t₁ t₂ sizes ![16722988182, 20146420901, 68528140537] ![372173053, 264281164, 36577960] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row201
