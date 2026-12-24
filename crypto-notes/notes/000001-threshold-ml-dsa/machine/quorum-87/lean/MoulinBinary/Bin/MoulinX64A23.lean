import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys23 : List Nat := [116958190464612, 29941296825593459, 116958140789620, 1962232837618097350003, 29941223744039278, 7664952239293297524, 7664972017600651620, 116958139872115]
theorem fns23 : keys23.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
