import CoordinatorBinary.BatchCoord.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.BatchCoordSrc
open Threshold Threshold.Processor
open Lang

theorem fine2 : (part 4 2 srcBatchCoord.L).all (·.2.fine) = true := by decide +kernel

end Small.BatchCoordSrc
