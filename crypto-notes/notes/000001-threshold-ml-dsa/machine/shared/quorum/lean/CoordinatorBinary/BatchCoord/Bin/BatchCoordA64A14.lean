import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys14 : List Nat := [1784639538, 456867738481, 116957905514102, 1962232837618097350003, 29941275552478053, 116958140790132, 29941296825593459, 116957938806377]
theorem fns14 : keys14.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
