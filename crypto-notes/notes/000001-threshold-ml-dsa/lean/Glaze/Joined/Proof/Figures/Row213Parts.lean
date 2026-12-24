import Glaze.Joined.Proof.Figures.Row213Data
/-! # Row 213: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row213

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 1428240363 8789992497 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 1223350175 9668587204 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 400993544 16402027817 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row213
