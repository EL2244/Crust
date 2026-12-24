import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys18 : List Nat := [7664973052687902068, 29941283991545653, 29941296825593459, 1918859106, 1962232837618097350003, 116958140135540, 30504246762104180, 456867275891]
theorem fns18 : keys18.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
