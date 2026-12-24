import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys16 : List Nat := [456866755437, 29941283807196275, 7664964316439012708, 7664968731984228401, 29941284091553651, 116958173684068, 7664968731984228400]
theorem fns16 : keys16.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
