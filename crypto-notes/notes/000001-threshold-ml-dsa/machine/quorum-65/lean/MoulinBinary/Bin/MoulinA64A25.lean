import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys25 : List Nat := [29941262399910194, 29941292464302132, 1962231699559439234163, 116958072764723, 116957939655031, 1962228331819664958820, 456867394098, 456867733860, 29941241092402481, 116958056249653, 456867394099, 7664952247632159095]
theorem fns25 : keys25.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
