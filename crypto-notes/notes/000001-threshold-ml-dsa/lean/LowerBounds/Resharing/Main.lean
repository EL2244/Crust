import LowerBounds.Resharing.Proof.Bound
/-! # A fixed key that changes committee: the theorems -/
namespace LowerBounds.Resharing

/-- For one schedule, the attack forges with chance at least `p - δ - ε - ν`. -/
theorem resharing : Claim := claim_holds
/-- In the class, the network and `N - 2f` new parties forge with chance at least `p - δ - ε - ν`. -/
theorem resharing_class : ClaimClass := claimClass_holds
/-- With ideal tokens that the verifier does not read, the chance is at least `p - δ`. -/
theorem resharing_ideal : ClaimIdeal := claimIdeal_holds

end LowerBounds.Resharing
