import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys15 : List Nat := [119157096543092, 29941284109380981, 125754284467568, 116958140790132, 29941292632206948, 1962230572640970830707, 29941283807196275]
theorem fns15 : keys15.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
