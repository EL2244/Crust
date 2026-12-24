import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys23 : List Nat := [116957955518324, 30504246711772275, 119157263789171, 116958072764722, 116958173688692, 119156928246373, 456867737187, 116957888406647, 116958139868011, 1962230572641138338931, 29941283840553586, 29941309576604004, 116958090066037, 456867670885, 7664963174379251047, 456867738739, 116957889720441, 29941283890885229, 456867738992, 7664974208000156523, 116958005650535]
theorem fns23 : keys23.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
