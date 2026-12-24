import Refine.Gyre.Witness.Gifts
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem keyF_first : partCheck 2702 8 (contexts.take 2) = true := by decide +kernel

end Refine.Gyre.Witness
