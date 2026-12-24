import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys23 : List Nat := [116958140789620, 116958057162087, 29941283940428659, 1784638263, 116958072760178, 1962232846379847216243, 29941283991545654, 29941271056901476, 29941283990631284, 29941262399910198, 7664970870911492460]
theorem fns23 : keys23.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
