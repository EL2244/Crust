import Refine.Gyre.Witness.KeyE
import Refine.Gyre.Witness.KeyERest
/-! # A run of the check in the kernel -/
namespace Refine.Gyre.Witness
set_option maxRecDepth 100000

theorem giftA_check : moveCheck 2109 = true := by decide +kernel

end Refine.Gyre.Witness
