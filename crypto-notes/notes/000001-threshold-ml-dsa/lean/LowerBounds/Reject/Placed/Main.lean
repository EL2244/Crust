import LowerBounds.Reject.Placed.Proof.Test
import LowerBounds.Reject.Placed.Proof.Bound
/-! # Rime's test in the class of the bound on local nonces: the theorems -/
namespace LowerBounds.Reject.Placed

/-- On fresh challenges that pass its filter, with all parties signing and unscreened keys, Rime's exact test is
key-free with error 2^-64 under free inputs, and passes at least once in 2.55, 5.33, 34.1 and 320 attempts at stock
rows for 2, 3, 5 and 7 signers, and once in 3.34 and 12.7 at rows with Gaussian key parts for 3 and 5. -/
theorem testInClass : TestInClass := testInClass_holds

/-- At the widths of these rows no test with a key-free proof passes more often than once in 1.58, 2.24, 5.2 and 13.7
attempts, and once in 2.4 and 6.29. -/
theorem noTestBelow : NoTestBelow := noTestBelow_holds

end LowerBounds.Reject.Placed
