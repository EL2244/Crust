import Ml87.Glaze.Joined.Proof.Figures.Row203Data
/-! # Row 203: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row203

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 1687885645 183765774 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 1479795406 117607430 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 554307738 11893221 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row203
