import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys24 : List Nat := [29941283991545717, 456867078514, 29941262399910194, 29941292464302132, 1962231699559439234163, 116958072764723, 116957939655031, 456867394098, 456867733860, 456867394099, 7664954421020028270, 7664952247632159095]
theorem fns24 : keys24.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
