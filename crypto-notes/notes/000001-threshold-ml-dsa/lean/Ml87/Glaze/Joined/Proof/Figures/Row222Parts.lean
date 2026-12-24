import Ml87.Glaze.Joined.Proof.Figures.Row222Data
/-! # Row 222: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row222

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 2842516138 221332404 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 2680744970 145648075 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 1581745260 15863230 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row222
