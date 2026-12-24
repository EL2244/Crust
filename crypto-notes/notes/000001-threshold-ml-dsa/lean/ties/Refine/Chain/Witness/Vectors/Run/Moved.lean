import Refine.Chain.Witness.Vectors.Check
/-! # Verify on signatures at another place or of another kind, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem otherMember : verifies ml65 keyA1 (signed digest0 1 vote9) final9By2 [] false = true := by decide +kernel
theorem claimAsVote : verifies ml65 keyA0 (signed digest0 0 vote9) attest9By0 [] false = true := by decide +kernel
theorem voteAsClaim : verifies ml65 keyA0 (signed digest0 0 claim9) final9By0 [] false = true := by decide +kernel

end Refine.Chain.Witness.Vectors
