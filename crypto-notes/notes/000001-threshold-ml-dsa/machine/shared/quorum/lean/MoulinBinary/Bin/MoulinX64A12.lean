import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys12 : List Nat := [1784639539, 1962230572641423814245, 456868065395, 1962230572640870822509, 7664957693885641803]
theorem fns12 : keys12.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
