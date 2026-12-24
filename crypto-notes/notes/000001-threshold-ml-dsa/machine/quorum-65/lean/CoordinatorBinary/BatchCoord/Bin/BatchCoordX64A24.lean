import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys24 : List Nat := [29941296809342839, 465457870189, 119157230757220, 1962232824363962231156, 7664968748979479864, 456867737187, 116958072764722, 456866951028, 116957905515635, 29941236763684468, 29941228088945006, 116958140655992, 116958140982644, 29941283806210935]
theorem fns24 : keys24.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
