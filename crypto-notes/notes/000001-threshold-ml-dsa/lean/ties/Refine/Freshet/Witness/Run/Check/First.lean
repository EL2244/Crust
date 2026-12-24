import Refine.Freshet.Witness.Run.Values
/-! # A run of the tests in the kernel -/
namespace Refine.Freshet.Run
set_option maxRecDepth 100000

theorem notarizes0 : notarizes 0 = true := by decide +kernel
theorem notarizes1 : notarizes 1 = true := by decide +kernel
theorem notarizes2 : notarizes 2 = true := by decide +kernel
theorem notarizes3 : notarizes 3 = true := by decide +kernel

end Refine.Freshet.Run
