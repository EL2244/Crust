import Ml87.Glaze.Joined.Proof.Figures.Row223Data
/-! # Row 223: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row223

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 18039272638 371662501 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 21957434363 263866417 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 80700130766 36494523 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row223
