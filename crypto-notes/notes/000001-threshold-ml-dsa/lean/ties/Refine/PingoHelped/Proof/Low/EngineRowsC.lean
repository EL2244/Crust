import Refine.Pingo.Proof.Engine.Circuit.Facts
/-! # Rows, by computation -/
namespace Refine.PingoHelped.Eng.Cc
open Refine.Pingo.Eng.Cc
theorem planned_7_17_6144 : ∀ r < 26, 1 ≤ r → Planned 7 17 6144 r := by decide +kernel
theorem fine_7_17_6144 : Fine 7 17 6144 := ⟨planned_7_17_6144, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_9_14_5632 : ∀ r < 26, 1 ≤ r → Planned 9 14 5632 r := by decide +kernel
theorem fine_9_14_5632 : Fine 9 14 5632 := ⟨planned_9_14_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.PingoHelped.Eng.Cc
