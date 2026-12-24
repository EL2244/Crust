import Refine.Chain.Witness.Vectors.Check
/-! # KeyGen and Sign for the members 0 and 1 of term a, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signA0 :
    skips seedA0 keyA0 (signed digest0 0 vote9) 0 4 = true ∧
    ends seedA0 keyA0 (signed digest0 0 vote9) 4 4 final9By0 = true ∧
    ends seedA0 keyA0 (signed digest0 0 claim9) 0 2 attest9By0 = true ∧
    ends seedA1 keyA1 (signed digest0 1 claim9) 0 1 attest9By1 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
