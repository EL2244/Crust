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
theorem planned_17_15_5888 : ∀ r < 26, 1 ≤ r → Planned 17 15 5888 r := by decide +kernel
theorem fine_17_15_5888 : Fine 17 15 5888 := ⟨planned_17_15_5888, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Cc

end Refine.Pingo.Eng
