import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys5 : List Nat := [456866884432, 119157147329902, 29941219717310836, 29941284108592229]
theorem fns5 : keys5.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
