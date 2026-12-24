import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys14 : List Nat := [29941275284763723, 119157130490981, 1784638258, 29941284007408491, 116957922413360, 119156996272749]
theorem fns14 : keys14.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
