import Ml87.Glaze.Joined.Proof.Figures.Row225Data
/-! # Row 225: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row225

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 1247779724 150339343 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 1047697021 93265930 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 306873645 8754098 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row225
