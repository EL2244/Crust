import Refine.Pingo.Proof.Engine.Circuit.Facts
/-! # Rows, by computation -/
namespace Refine.PingoHelped.Eng.Cc
open Refine.Pingo.Eng.Cc
theorem planned_6_13_5632 : ∀ r < 26, 1 ≤ r → Planned 6 13 5632 r := by decide +kernel
theorem fine_6_13_5632 : Fine 6 13 5632 := ⟨planned_6_13_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_6_15_5888 : ∀ r < 26, 1 ≤ r → Planned 6 15 5888 r := by decide +kernel
theorem fine_6_15_5888 : Fine 6 15 5888 := ⟨planned_6_15_5888, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_7_15_5888 : ∀ r < 26, 1 ≤ r → Planned 7 15 5888 r := by decide +kernel
theorem fine_7_15_5888 : Fine 7 15 5888 := ⟨planned_7_15_5888, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.PingoHelped.Eng.Cc
