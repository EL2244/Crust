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
theorem planned_4_14_5632 : ∀ r < 26, 1 ≤ r → Planned 4 14 5632 r := by decide +kernel
theorem fine_4_14_5632 : Fine 4 14 5632 := ⟨planned_4_14_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_7_12_5376 : ∀ r < 26, 1 ≤ r → Planned 7 12 5376 r := by decide +kernel
theorem fine_7_12_5376 : Fine 7 12 5376 := ⟨planned_7_12_5376, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem planned_7_13_5632 : ∀ r < 26, 1 ≤ r → Planned 7 13 5632 r := by decide +kernel
theorem fine_7_13_5632 : Fine 7 13 5632 := ⟨planned_7_13_5632, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Cc

end Refine.Pingo.Eng
