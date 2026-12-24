import Refine.Chain.Witness.Vectors.Check
/-! # KeyGen and Sign for member 2 of term a, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signA2 :
    ends seedA2 keyA2 (signed digest0 2 vote9) 0 3 final9By2 = true ∧
    skips seedA2 keyA2 (signed digest0 2 claim9) 0 5 = true ∧
    skips seedA2 keyA2 (signed digest0 2 claim9) 5 4 = true ∧
    ends seedA2 keyA2 (signed digest0 2 claim9) 9 4 attest9By2 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
