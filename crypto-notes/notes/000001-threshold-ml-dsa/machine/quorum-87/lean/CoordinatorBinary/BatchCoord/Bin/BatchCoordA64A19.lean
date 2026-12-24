import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys19 : List Nat := [29941228290271596, 116958174345016, 29941284109380979, 29941283856671084, 116958056249654, 1962230572640904375396, 29941301054172514, 29941219483346277, 29941236696049780, 1962232841934739698539, 30504177992756339, 116958073940327, 7664952166279246434]
theorem fns19 : keys19.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
