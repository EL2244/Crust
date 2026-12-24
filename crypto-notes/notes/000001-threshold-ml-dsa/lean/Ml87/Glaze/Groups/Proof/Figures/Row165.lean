import Ml87.Glaze.Groups.Proof.Figures.Row165Tables
import Ml87.Glaze.Groups.Proof.Figures.Row165Parts
import Ml87.Glaze.Groups.Proof.Figures.Row165Sizes
/-! # Row 165: all checks -/
namespace Glaze.Game.Joined.Qty.Row165

theorem row : ∀ L ∈ lines, L.number = 165 → rowWith L choice (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (2488990053 + 2302983711 + 1198377503 + 15 : ℕ) (3 ^ 16)) (mkRat (185635210 + 118983403 + 12076756 + 15 : ℕ) (3 ^ 16)) = true := by
  decide +kernel
theorem passed : Passed 165 choice t₀ t₁ t₂ sizes ![2488990053, 2302983711, 1198377503] ![185635210, 118983403, 12076756] :=
  ⟨⟨valid₀, valid₁⟩, ⟨table₀, table₁, table₂, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨part₀, part₁, part₂⟩, sizes_of (by decide +kernel) size₀ size₁ size₂ size₃, row⟩

end Glaze.Game.Joined.Qty.Row165
