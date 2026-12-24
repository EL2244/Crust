import Refine.Gyre.Witness.Keys
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem keyA_check : keyCheck 2109 147 = true := by decide +kernel

end Refine.Gyre.Witness
