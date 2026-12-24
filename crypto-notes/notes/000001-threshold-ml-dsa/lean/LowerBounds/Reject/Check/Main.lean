import LowerBounds.Reject.Check.Proof.Any
/-! # An error and the verifier's check, together: the theorems -/
namespace LowerBounds.Reject.Check

/-- In L1 distance, a level that key parts of mass π stay under at each response gives the weighted bound for one
party, with λ = 1 + 1/π. -/
theorem weightedQuantile : WeightedQuantile := weightedQuantile_holds

/-- With passes in a set of responses and an error ε under free inputs, p (1 - 2 ε Σ λ_j) is at most the mass of the
product of the weights on that set. -/
theorem errorAndCheck : ErrorAndCheck := errorAndCheck_holds

/-- For boxes whose passes verify, p (1 - 2 ε T (1 + 1/π)) is at most the exact formula at the shifts that key parts of
mass π reach. -/
theorem boxErrorAndCheck : BoxErrorAndCheck := boxErrorAndCheck_holds

/-- At the largest shift the factor is the one of the exact formula. -/
theorem boxFactorAtLargest : BoxFactorAtLargest := boxFactorAtLargest_holds

/-- For any widths, shifts of at least b0 ≤ 196 and T ≤ 1000, p (1 - 2 ε T (1 + 1/π)) is at most
exp(-min(b0 T^1.5 / 784, 17.5)). -/
theorem boxErrorAnyWidths : BoxErrorAnyWidths := boxErrorAnyWidths_holds

end LowerBounds.Reject.Check
