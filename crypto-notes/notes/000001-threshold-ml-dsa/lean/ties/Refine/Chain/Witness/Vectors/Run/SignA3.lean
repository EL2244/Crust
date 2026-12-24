import Refine.Chain.Witness.Vectors.Check
/-! # KeyGen and Sign for member 3 of term a, and KeyGen for member 2 of term b, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signA3 :
    skips seedA3 keyA3 (signed digest0 3 vote9) 0 4 = true ∧
    ends seedA3 keyA3 (signed digest0 3 vote9) 4 4 final9By3 = true ∧
    skips seedB2 keyB2 [] 0 0 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
