import CallerBinary.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.ChecksSrc
open Threshold Threshold.Processor
open Lang

theorem fine2 : (part 4 2 srcChecks.L).all (·.2.fine) = true := by decide +kernel

end Small.ChecksSrc
