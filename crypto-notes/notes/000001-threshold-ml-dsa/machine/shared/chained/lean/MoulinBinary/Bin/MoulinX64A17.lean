import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys17 : List Nat := [7664968731984228401, 29941284058655865, 29941275284763723, 29941284007408491, 29941284109380981, 29941279829878643]
theorem fns17 : keys17.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
