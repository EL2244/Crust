import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys22 : List Nat := [29941301054172514, 29941241092006961, 456867738724, 29941292631815283, 116958072761957, 116957923010917, 29941292464302135, 125754183086963, 125754283746932, 116958056249654, 1962232841934739698539, 456867080564]
theorem fns22 : keys22.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
