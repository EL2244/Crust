import Refine.Gyre.Witness.KeyF
import Refine.Gyre.Witness.KeyFRest
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem giftB_check : moveCheck 2702 = true := by decide +kernel

end Refine.Gyre.Witness
