import Ml87.Glaze.Joined.Proof.Figures.Row204Data
/-! # Row 204: the parts of the lower tail, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row204

theorem part₀ : choice.down.part 0 choice.a₁ choice.a₃ 5233378031 176297236 = true := by decide +kernel
theorem part₁ : choice.down.part 21 choice.a₁ choice.a₃ 5361884683 112109273 = true := by decide +kernel
theorem part₂ : choice.down.part 42 choice.a₁ choice.a₃ 5488712410 11158526 = true := by decide +kernel

end Glaze.Game.Joined.Qty.Row204
