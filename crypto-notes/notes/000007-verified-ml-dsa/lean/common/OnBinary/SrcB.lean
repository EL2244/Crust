import OnBinary.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
open MlDsa MlDsa.Processor
namespace Small.BinSrc
open Lang

theorem top : srcBin.E.all (fun x => x.2.top && sizesOk x.2.head) = true := by decide +kernel
theorem fine0 : (part 2 0 srcBin.L).all (·.2.fine) = true := by decide +kernel
theorem fine1 : (part 2 1 srcBin.L).all (·.2.fine) = true := by decide +kernel

end Small.BinSrc
