import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys15 : List Nat := [502330522166679108024179, 29941284092213107, 30504246762104180, 1918859106, 7664973052687902068, 29941296826836299, 116957938806387, 1784639540, 29941283822855019]
theorem fns15 : keys15.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
