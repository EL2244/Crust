import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys3 : List Nat := [119157096279667, 456866884427]
theorem fns3 : keys3.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
