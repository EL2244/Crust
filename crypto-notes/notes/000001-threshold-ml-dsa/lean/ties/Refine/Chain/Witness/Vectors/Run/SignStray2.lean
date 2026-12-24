import Refine.Chain.Witness.Vectors.Check
/-! # Sign on header 10 by member 2 of term a, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signStray2 :
    skips seedA2 keyA2 (signed digest0 2 vote10) 0 4 = true ∧
    ends seedA2 keyA2 (signed digest0 2 vote10) 4 4 stray2 = true ∧
    ends seedA2 keyA2 (signed digest0 2 claim10) 0 3 strayClaim2 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
