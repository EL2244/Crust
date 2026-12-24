import Glaze.Joined.Proof.Figures.Row214Data
/-! # Row 214: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row214

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 994346828 127888250891 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 808718029 200895651351 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 200491114 4819249014889 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row214
