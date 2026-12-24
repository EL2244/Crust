import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys12 : List Nat := [7664957693885641803, 1784639093, 7664968731984228462, 116957956695406, 1962232560511186072173]
theorem fns12 : keys12.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
