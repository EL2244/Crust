import Ml87.Glaze.Groups.Proof.Figures.Row161Tables
import Ml87.Glaze.Groups.Proof.Figures.Row161Parts
import Ml87.Glaze.Groups.Proof.Figures.Row161Sizes
/-! # Row 161: all checks -/
namespace Glaze.Game.Joined.Qty.Row161

theorem row : ∀ L ∈ lines, L.number = 161 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (1833094121 + 1625734789 + 652014938 + 15 : ℕ) (3 ^ 16)) (mkRat (186036064 + 119286986 + 12117030 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 161 choice t₀ t₁ t₂ sizes ![1833094121, 1625734789, 652014938] ![186036064, 119286986, 12117030] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row161
