import Refine.Gyre.Witness.Gifts
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem keyF_rest : partCheck 2702 8 (contexts.drop 2) = true := by decide +kernel

end Refine.Gyre.Witness
