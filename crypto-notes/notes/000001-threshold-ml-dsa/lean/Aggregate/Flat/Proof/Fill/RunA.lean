import Aggregate.Flat.Proof.Fill.Rank

/-! # The kernel finds the bit that each position defines -/

namespace Aggregate.Full
theorem runs0 : Runs 0 := by rw [Runs, run_eq]; decide +kernel
theorem runs7 : Runs 7 := by rw [Runs, run_eq]; decide +kernel
end Aggregate.Full
