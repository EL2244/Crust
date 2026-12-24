import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys21 : List Nat := [116957972622437, 116957938806387, 116957905514102, 1962230572641089250672, 502330522166679108024179, 29941297009750644, 29941275552478053]
theorem fns21 : keys21.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
