import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys4 : List Nat := [29941297010012261, 1784638260]
theorem fns4 : keys4.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
