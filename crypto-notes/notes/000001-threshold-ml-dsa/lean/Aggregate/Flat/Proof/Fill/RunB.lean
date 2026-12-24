import Aggregate.Flat.Proof.Fill.Rank

/-! # The kernel finds the bit that each position defines -/

namespace Aggregate.Full
theorem runs1 : Runs 1 := by rw [Runs, run_eq]; decide +kernel
end Aggregate.Full
