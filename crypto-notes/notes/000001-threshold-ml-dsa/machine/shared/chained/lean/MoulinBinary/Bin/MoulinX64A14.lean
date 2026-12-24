import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys14 : List Nat := [1962230572640870822509, 7664957693885641803, 7664968663181127283, 1962232560511186072173, 7664955477396834670]
theorem fns14 : keys14.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
