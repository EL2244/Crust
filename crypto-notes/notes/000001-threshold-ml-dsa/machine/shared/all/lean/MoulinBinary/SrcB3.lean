import MoulinBinary.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.MoulinSrc
open Threshold Threshold.Processor
open Lang

theorem fine3 : (part 4 3 srcMoulin.L).all (·.2.fine) = true := by decide +kernel

end Small.MoulinSrc
