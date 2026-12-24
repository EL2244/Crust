import Glaze.Joined.Proof.Figures.Row211Data
/-! # Row 211: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row211

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 21774610990 1925794381539 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 27193033063 4382329644201 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 121329093584 1929039065395085 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row211
