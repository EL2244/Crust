import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys15 : List Nat := [116957972622437, 456866755437, 29941297009750644, 29941283807196275, 7664964316439012708, 29941236913761329, 7664968731984228401]
theorem fns15 : keys15.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
