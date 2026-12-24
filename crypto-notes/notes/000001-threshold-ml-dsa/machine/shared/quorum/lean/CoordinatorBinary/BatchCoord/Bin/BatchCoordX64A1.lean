import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys1 : List Nat := [7664968675965956980]
theorem fns1 : keys1.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
