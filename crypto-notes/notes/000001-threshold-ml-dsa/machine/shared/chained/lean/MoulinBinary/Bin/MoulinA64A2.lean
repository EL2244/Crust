import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys2 : List Nat := [7664968675965956980, 29941284024449140]
theorem fns2 : keys2.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
