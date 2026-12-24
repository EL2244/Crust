import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys22 : List Nat := [29941296826836299, 116958190461292, 7664973052687902068, 29941283991545653, 456866755437, 116958190464612, 29941296825593459, 116958140789620]
theorem fns22 : keys22.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
