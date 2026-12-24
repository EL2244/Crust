import LowerBounds.Resharing.Joined.Proof.Copy
/-! # The bound on resharing, with ML-DSA signatures as bytes: the theorems -/
namespace LowerBounds.Resharing.Joined

/-- With `t₀` public, the network and the new parties that are neither late nor silent forge under the stock verifier
with chance `p - δ` less the loss of simulating the late parties' signatures. -/
theorem resharingBytes : Claim := claim_holds
/-- For unused stock keys the same holds with no `t₀`, at two terms of MLWE for each key. -/
theorem resharingUnused : ClaimUnused := claimUnused_holds

end LowerBounds.Resharing.Joined
