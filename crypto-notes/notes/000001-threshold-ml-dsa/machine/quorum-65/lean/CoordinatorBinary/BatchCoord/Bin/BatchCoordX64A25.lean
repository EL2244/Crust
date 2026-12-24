import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys25 : List Nat := [116958139868279, 29941236779808884, 116957955845750, 116957922414640, 1962233397248040070007, 456867670903, 7664968714854691443, 119157028908134, 116958056249683, 7664955494677181555, 456867537255, 29941283840553586, 7664965356123546980, 119157263789171, 116957922685541, 1962233397261110310003]
theorem fns25 : keys25.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
