import Glaze.Joined.Proof.Figures.Row212Data
/-! # Row 212: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row212

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 1982369694 123772145924 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 1778628641 194584270003 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 767112979 4877674162825 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row212
