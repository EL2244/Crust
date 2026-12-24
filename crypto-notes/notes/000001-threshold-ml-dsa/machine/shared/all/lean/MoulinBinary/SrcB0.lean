import MoulinBinary.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.MoulinSrc
open Threshold Threshold.Processor
open Lang

theorem top : srcMoulin.E.all (fun x => x.2.top && sizesOk x.2.head) = true := by decide +kernel
theorem fine0 : (part 4 0 srcMoulin.L).all (·.2.fine) = true := by decide +kernel

end Small.MoulinSrc
