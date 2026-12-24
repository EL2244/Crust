import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys19 : List Nat := [456867737463, 116958072764723, 29941266861942641, 116958174345016, 1784639540, 116957972624499, 29941283856671084, 29941223811605619, 7664970870911492460]
theorem fns19 : keys19.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
