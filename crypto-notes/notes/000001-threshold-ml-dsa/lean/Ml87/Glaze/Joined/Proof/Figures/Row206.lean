import Ml87.Glaze.Joined.Proof.Figures.Row206Tables
import Ml87.Glaze.Joined.Proof.Figures.Row206Parts
import Ml87.Glaze.Joined.Proof.Figures.Row206Sizes
/-! # Row 206: all checks -/
namespace Glaze.Game.Joined.Qty.Row206

theorem row : ∀ L ∈ lines, L.number = 206 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1594837483 + 1387204631 + 496319624 + 15 : ℕ) (3 ^ 16)) (mkRat (184146247 + 117877505 + 11928283 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 206 choice t₀ t₁ t₂ sizes ![1594837483, 1387204631, 496319624] ![184146247, 117877505, 11928283] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row206
