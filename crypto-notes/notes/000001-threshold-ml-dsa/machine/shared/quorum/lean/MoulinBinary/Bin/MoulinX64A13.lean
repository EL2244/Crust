import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys13 : List Nat := [116958005911922, 7664968663181127283, 1962232560511186072173, 7664955477396834670, 29941283923522405]
theorem fns13 : keys13.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
