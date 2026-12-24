import LowerBounds.Trapdoor.Hedged.Proof.Stock
/-! # From the hedged signer to the signer on uniform nonces: the theorems -/
namespace LowerBounds.Trapdoor.Hedged
theorem swap : SwapClaim := swap_claim
theorem known : KnownClaim := known_claim
theorem transfer : TransferClaim := transfer_claim
theorem hides : HidesClaim := hides_claim
theorem exact : ExactClaim := exact_claim
theorem mldsa65 : Mldsa65Claim := mldsa65_claim
end LowerBounds.Trapdoor.Hedged
