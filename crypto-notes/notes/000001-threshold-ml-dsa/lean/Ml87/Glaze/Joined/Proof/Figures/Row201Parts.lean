import Ml87.Glaze.Joined.Proof.Figures.Row201Data
/-! # Row 201: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row201

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 16722988182 372173053 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 20146420901 264281164 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 68528140537 36577960 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row201
