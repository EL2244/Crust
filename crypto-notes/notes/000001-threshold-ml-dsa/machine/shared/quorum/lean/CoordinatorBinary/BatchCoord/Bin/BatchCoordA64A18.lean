import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys18 : List Nat := [29941262399910194, 29941292464302132, 1962231699559439234163, 116958072764723, 116957939655031, 456867733860, 116958056249653, 7664952247632159095, 29941292631815283, 29941292464302135, 116957923010917, 29941283823383667]
theorem fns18 : keys18.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
