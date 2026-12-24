import Refine.Freshet.Witness.Run.Values
/-! # A run of the tests in the kernel -/
namespace Refine.Freshet.Run
set_option maxRecDepth 100000

theorem vouchesFor0 : vouchesFor 0 = true := by decide +kernel
theorem vouchesFor1 : vouchesFor 1 = true := by decide +kernel

end Refine.Freshet.Run
