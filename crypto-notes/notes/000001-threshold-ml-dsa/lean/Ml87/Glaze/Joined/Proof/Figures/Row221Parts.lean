import Ml87.Glaze.Joined.Proof.Figures.Row221Data
/-! # Row 221: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row221

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 2413117371 182608297 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 2223058214 116742356 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 1125103676 11778725 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row221
