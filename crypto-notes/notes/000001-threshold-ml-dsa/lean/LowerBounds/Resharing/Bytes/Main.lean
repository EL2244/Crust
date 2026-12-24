import LowerBounds.Resharing.Bytes.Proof.Hidden
/-! # Late parties' ML-DSA signatures can be played without their keys: the theorems -/
namespace LowerBounds.Resharing.Bytes

/-- With drawn nonces and `t₀` public, the attack succeeds as often as the honest run, up to the loss. -/
theorem signaturesAsBytes : Claim := claim_holds
/-- The same for any distribution of the matrices. -/
theorem anyMatrix : ClaimAnyMatrix := anyMatrix_holds
/-- The played part calls the true hash at most `qh + (L + 2) qs` times. -/
theorem attackCalls : ClaimCalls := calls_holds
/-- For drawn nonces, 33 late parties and 1,000 attempts a signature, the loss of simulating late parties' signatures
is at most 2^-380 at 2^64 calls of the hash and 2^40 signatures in each part of the run. -/
theorem lossSize : Size := size_holds
/-- For unused stock keys the attack needs no `t₀`, at two terms of MLWE for each late party. -/
theorem unusedKeys : ClaimHidden := claimHidden_holds

end LowerBounds.Resharing.Bytes
