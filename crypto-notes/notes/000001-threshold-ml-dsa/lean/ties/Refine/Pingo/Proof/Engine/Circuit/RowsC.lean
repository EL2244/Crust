import Refine.Pingo.Proof.Engine.Circuit.Facts
/-! # Rows, by computation -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
theorem planned_9_13_5632 : ∀ r < 26, 1 ≤ r → Planned 9 13 5632 r := by decide +kernel
theorem fine_9_13_5632 : Fine 9 13 5632 := ⟨planned_9_13_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_13_14_5632 : ∀ r < 26, 1 ≤ r → Planned 13 14 5632 r := by decide +kernel
theorem fine_13_14_5632 : Fine 13 14 5632 := ⟨planned_13_14_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Cc

end Refine.Pingo.Eng
