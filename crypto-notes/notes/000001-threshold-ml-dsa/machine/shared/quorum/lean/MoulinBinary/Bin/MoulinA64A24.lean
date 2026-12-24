import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys24 : List Nat := [116958057162087, 116958072760178, 1962232846379847216243, 29941283991545654, 29941271056901476, 29941283990631284, 29941283991545717, 7664974208050749804, 29941262399910198, 7664970870911492460, 29941279746975086]
theorem fns24 : keys24.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
