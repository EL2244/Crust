import Refine.Gyre.Witness.Gifts
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem keyG_first : partCheck 7991 167 (contexts.take 2) = true := by decide +kernel

end Refine.Gyre.Witness
