import Aggregate.Flat.Proof.Fill.Rank

/-! # The kernel finds the bit that each position defines -/

namespace Aggregate.Full
theorem runs4 : Runs 4 := by rw [Runs, run_eq]; decide +kernel
end Aggregate.Full
