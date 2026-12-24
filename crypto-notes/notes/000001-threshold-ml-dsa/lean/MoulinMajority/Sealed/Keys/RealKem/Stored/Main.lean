import MoulinMajority.Sealed.Keys.RealKem.Stored.Circuits
import MoulinMajority.Sealed.Keys.RealKem.Stored.Runs
/-! # The theorems on stored shares for key runs with a KEM that all can run -/
namespace MoulinMajority.Sealed.Keys.RealKem.Stored
theorem test_is_exact : TestIsExact := testIsExact
theorem one_suffices : OneSuffices := oneSuffices
theorem full_when_held : FullWhenHeld := fullWhenHeld
theorem task_full : TaskFull := taskFull
theorem consistent : Consistent := RealKem.consistent
theorem consistent_quantum : ConsistentQuantum := consistentQuantum
theorem consistent_borne : ConsistentBorne := consistentBorne
theorem uncapped : Uncapped := RealKem.uncapped
theorem grows : Grows := RealKem.grows
theorem tested_in_bound : TestedInBound := Shape.testedIn
theorem figures : ConsistentFigures := consistentFigures
theorem bends : Bends := Seen.real_bends
theorem swaps : Swaps := Seen.real_swaps
end MoulinMajority.Sealed.Keys.RealKem.Stored
