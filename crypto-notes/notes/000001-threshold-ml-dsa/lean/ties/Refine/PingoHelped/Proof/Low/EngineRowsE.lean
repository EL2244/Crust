import Refine.Pingo.Proof.Engine.Circuit.Facts
/-! # Rows, by computation -/
namespace Refine.PingoHelped.Eng.Cc
open Refine.Pingo.Eng.Cc
theorem planned_17_14_5632 : ∀ r < 26, 1 ≤ r → Planned 17 14 5632 r := by decide +kernel
theorem fine_17_14_5632 : Fine 17 14 5632 := ⟨planned_17_14_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.PingoHelped.Eng.Cc
