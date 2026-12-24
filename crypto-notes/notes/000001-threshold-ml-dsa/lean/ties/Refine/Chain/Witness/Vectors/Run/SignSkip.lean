import Refine.Chain.Witness.Vectors.Check
/-! # Sign on the nullify vote for view 11, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signSkip :
    skips seedA2 keyA2 (signed digest0 2 (.nullify 0 11)) 0 4 = true ∧
    skips seedA2 keyA2 (signed digest0 2 (.nullify 0 11)) 4 4 = true ∧
    ends seedA2 keyA2 (signed digest0 2 (.nullify 0 11)) 8 3 skip11By2 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
