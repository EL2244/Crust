import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys5 : List Nat := [7664964273490519397, 29941284041942382, 7738700813193404262]
theorem fns5 : keys5.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
