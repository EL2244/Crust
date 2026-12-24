import CoordinatorBinary.BatchCoord.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.BatchCoordSrc
open Threshold Threshold.Processor
open Lang

theorem top : srcBatchCoord.E.all (fun x => x.2.top && sizesOk x.2.head) = true := by decide +kernel
theorem fine0 : (part 4 0 srcBatchCoord.L).all (·.2.fine) = true := by decide +kernel

end Small.BatchCoordSrc
