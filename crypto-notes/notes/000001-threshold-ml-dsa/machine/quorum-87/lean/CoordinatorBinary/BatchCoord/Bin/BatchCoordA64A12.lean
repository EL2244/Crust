import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys12 : List Nat := [29941283807196275, 29941236913761329, 7664968731984228401, 29941284091553651, 116958173684068, 7664968731984228400, 29941284109380981]
theorem fns12 : keys12.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
