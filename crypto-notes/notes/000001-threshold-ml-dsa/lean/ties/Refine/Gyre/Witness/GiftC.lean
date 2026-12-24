import Refine.Gyre.Witness.KeyG
import Refine.Gyre.Witness.KeyGRest
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem giftC_check : moveCheck 7991 = true := by decide +kernel

end Refine.Gyre.Witness
