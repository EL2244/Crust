import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys19 : List Nat := [29941275552478053, 116958140790132, 29941296825593459, 456867930489, 116958139872115, 7664972017600651620, 116957938806377, 502330522166679108024179]
theorem fns19 : keys19.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
