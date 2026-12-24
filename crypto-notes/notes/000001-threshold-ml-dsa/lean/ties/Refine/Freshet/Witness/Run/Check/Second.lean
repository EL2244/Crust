import Refine.Freshet.Witness.Run.Values
/-! # A run of the tests in the kernel -/
namespace Refine.Freshet.Run
set_option maxRecDepth 100000

theorem finalizes0 : finalizes 0 = true := by decide +kernel
theorem finalizes1 : finalizes 1 = true := by decide +kernel
theorem finalizes2 : finalizes 2 = true := by decide +kernel
theorem finalizes3 : finalizes 3 = true := by decide +kernel

end Refine.Freshet.Run
