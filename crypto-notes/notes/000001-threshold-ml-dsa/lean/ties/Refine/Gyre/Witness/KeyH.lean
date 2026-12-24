import Refine.Gyre.Witness.Gifts
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem keyH_link : partCheck 4 199 (contexts.take 1) = true := by decide +kernel

end Refine.Gyre.Witness
