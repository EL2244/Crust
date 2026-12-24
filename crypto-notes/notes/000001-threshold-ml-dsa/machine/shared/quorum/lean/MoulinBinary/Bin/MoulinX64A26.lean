import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys26 : List Nat := [30229342934492526, 7664970913744712561, 456867997029, 29941262399910198, 29941271056901476, 29941241092402481, 7664963174381414757, 1962232846379847216243, 29941284109380979, 1962228331819664958820]
theorem fns26 : keys26.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
