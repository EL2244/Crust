import Refine.Freshet.Witness.Run.Values
/-! # A run of the tests in the kernel -/
namespace Refine.Freshet.Run
set_option maxRecDepth 100000

theorem signsVote0 : signsVote 0 = true := by decide +kernel
theorem signsVote1 : signsVote 1 = true := by decide +kernel
theorem signsVote2 : signsVote 2 = true := by decide +kernel

end Refine.Freshet.Run
