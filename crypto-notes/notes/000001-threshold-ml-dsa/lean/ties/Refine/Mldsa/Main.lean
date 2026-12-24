import Refine.Mldsa.Proof.Claim
import Refine.Mldsa.Proof.Parts
/-! # The crate mldsa computes FIPS 204: top theorems -/
namespace Refine.Mldsa

theorem refines : Claim := claim_holds
theorem parts : Parts := parts_hold
theorem assembledVerifies : AssembledVerifies := assembled_verifies
theorem meetsGames : MeetsGames := meets_games

end Refine.Mldsa
