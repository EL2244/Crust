import Refine.Pingo.Proof.Engine.Circuit.Facts
/-! # Rows, by computation -/
namespace Refine.PingoHelped.Eng.Cc
open Refine.Pingo.Eng.Cc
theorem planned_12_14_5632 : ∀ r < 26, 1 ≤ r → Planned 12 14 5632 r := by decide +kernel
theorem fine_12_14_5632 : Fine 12 14 5632 := ⟨planned_12_14_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_13_13_5632 : ∀ r < 26, 1 ≤ r → Planned 13 13 5632 r := by decide +kernel
theorem fine_13_13_5632 : Fine 13 13 5632 := ⟨planned_13_13_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.PingoHelped.Eng.Cc
