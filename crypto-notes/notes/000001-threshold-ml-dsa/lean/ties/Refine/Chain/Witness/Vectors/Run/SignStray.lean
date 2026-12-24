import Refine.Chain.Witness.Vectors.Check
/-! # Sign on header 10 by the members 0 and 1 of term a, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signStray :
    ends seedA0 keyA0 (signed digest0 0 vote10) 0 3 stray0 = true ∧
    ends seedA0 keyA0 (signed digest0 0 claim10) 0 2 strayClaim0 = true ∧
    ends seedA1 keyA1 (signed digest0 1 vote10) 0 3 stray1 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
