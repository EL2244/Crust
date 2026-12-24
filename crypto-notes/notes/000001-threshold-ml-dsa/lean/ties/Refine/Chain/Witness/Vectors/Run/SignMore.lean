import Refine.Chain.Witness.Vectors.Check
/-! # Sign on the nullify vote for view 12 and on the attestations of header 10, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signMore :
    ends seedA2 keyA2 (signed digest0 2 (.nullify 0 12)) 0 3 skip12By2 = true ∧
    ends seedB3 keyB3 (signed digest9 1 claim10) 0 2 attest10By3 = true ∧
    ends seedB4 keyB4 (signed digest9 2 claim10) 0 1 attest10By4 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Refine.Chain.Witness.Vectors
