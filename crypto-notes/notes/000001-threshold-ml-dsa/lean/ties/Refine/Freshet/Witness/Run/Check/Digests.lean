import Refine.Freshet.Witness.Run.Values
/-! # A run of the tests in the kernel -/
namespace Refine.Freshet.Run
set_option maxRecDepth 100000

theorem digests_check : digests = true := by decide +kernel
theorem opens_check : opens = true := by decide +kernel

end Refine.Freshet.Run
