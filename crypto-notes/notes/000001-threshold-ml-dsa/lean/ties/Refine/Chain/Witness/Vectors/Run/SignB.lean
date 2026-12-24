import Refine.Chain.Witness.Vectors.Check
/-! # KeyGen and Sign for the members 3 to 5 of term b, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signB :
    ends seedB3 keyB3 (signed digest9 1 vote10) 0 4 final10By3 = true ∧
    ends seedB4 keyB4 (signed digest9 2 vote10) 0 3 final10By4 = true ∧
    ends seedB5 keyB5 (signed digest9 3 vote10) 0 1 final10By5 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
