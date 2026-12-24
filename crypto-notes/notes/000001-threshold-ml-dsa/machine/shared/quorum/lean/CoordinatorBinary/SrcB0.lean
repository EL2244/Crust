import CoordinatorBinary.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.PhaseCoordSrc
open Threshold Threshold.Processor
open Lang

theorem top : srcPhaseCoord.E.all (fun x => x.2.top && sizesOk x.2.head) = true := by decide +kernel
theorem fine0 : (part 4 0 srcPhaseCoord.L).all (·.2.fine) = true := by decide +kernel

end Small.PhaseCoordSrc
