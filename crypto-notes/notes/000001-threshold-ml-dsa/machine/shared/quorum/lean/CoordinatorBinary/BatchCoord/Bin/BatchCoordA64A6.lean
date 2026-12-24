import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys6 : List Nat := [1962228602213590070644, 29941228206646899, 456868065395, 29941275284763730]
theorem fns6 : keys6.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
