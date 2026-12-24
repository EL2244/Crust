import LowerBounds.Reject.Placed.Shared.Proof.Rows
/-! # Rime's test at 3 of 5: the theorems -/
namespace LowerBounds.Reject.Placed.Shared

/-- On fresh challenges that pass its filter, with unscreened keys, Rime's exact test at 3 of 5 is key-free with error `2^-64` under free inputs, and
passes at least once in 11.7 attempts with stock pieces and once in 6.38 with Gaussian pieces. -/
theorem testInClass : TestInClass := testInClass_holds

/-- At the widths and key parts of these rows no test with a key-free proof passes more often than once in 2.19 and 2.45
attempts. -/
theorem noTestBelow : NoTestBelow := noTestBelow_holds

/-- At the widths of Rime's stock and Gaussian rows for 3 of 5, on fresh challenges that pass its filter, the test on
the key part alone is key-free with error 2^-64 under free inputs and passes at least once in 4.92 and 3.21 attempts,
so no lower bound on attempts for such tests can exceed these counts. -/
theorem keyPartAlone : KeyPartAlone := keyPartAlone_holds

end LowerBounds.Reject.Placed.Shared
