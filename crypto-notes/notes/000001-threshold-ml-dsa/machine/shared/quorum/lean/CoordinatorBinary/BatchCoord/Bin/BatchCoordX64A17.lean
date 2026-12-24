import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys17 : List Nat := [116957938806387, 116957905514102, 1962230572641089250672, 502330522166679108024179, 29941275552478053, 1784639538, 116957938806377, 29941296826836299]
theorem fns17 : keys17.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
