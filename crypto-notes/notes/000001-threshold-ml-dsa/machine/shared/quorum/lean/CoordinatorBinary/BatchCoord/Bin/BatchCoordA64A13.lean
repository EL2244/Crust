import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys13 : List Nat := [119156996272749, 116957922413360, 1962230572640970830707, 29941275284763723, 29941292632206948, 125754284467568, 1962230572641089250672]
theorem fns13 : keys13.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
