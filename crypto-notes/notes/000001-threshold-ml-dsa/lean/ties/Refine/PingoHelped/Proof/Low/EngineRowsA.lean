import Refine.Pingo.Proof.Engine.Circuit.Facts
/-! # Rows, by computation -/
namespace Refine.PingoHelped.Eng.Cc
open Refine.Pingo.Eng.Cc
theorem planned_3_13_5632 : ∀ r < 26, 1 ≤ r → Planned 3 13 5632 r := by decide +kernel
theorem fine_3_13_5632 : Fine 3 13 5632 := ⟨planned_3_13_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_4_13_5632 : ∀ r < 26, 1 ≤ r → Planned 4 13 5632 r := by decide +kernel
theorem fine_4_13_5632 : Fine 4 13 5632 := ⟨planned_4_13_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_5_14_5632 : ∀ r < 26, 1 ≤ r → Planned 5 14 5632 r := by decide +kernel
theorem fine_5_14_5632 : Fine 5 14 5632 := ⟨planned_5_14_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_5_15_5888 : ∀ r < 26, 1 ≤ r → Planned 5 15 5888 r := by decide +kernel
theorem fine_5_15_5888 : Fine 5 15 5888 := ⟨planned_5_15_5888, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.PingoHelped.Eng.Cc
