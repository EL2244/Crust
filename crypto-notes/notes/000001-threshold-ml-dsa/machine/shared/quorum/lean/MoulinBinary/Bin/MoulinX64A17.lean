import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys17 : List Nat := [29941284007408491, 7664952170306171749, 116957922413360, 116958190661495, 29941284109380981, 29941279829878643]
theorem fns17 : keys17.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
