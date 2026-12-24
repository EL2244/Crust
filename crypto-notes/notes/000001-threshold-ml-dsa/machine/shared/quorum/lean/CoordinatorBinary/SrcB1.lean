import CoordinatorBinary.Src
import Small.SrcKit
/-! The static check of each procedure on its own text. -/
namespace Small.PhaseCoordSrc
open Threshold Threshold.Processor
open Lang

theorem fine1 : (part 4 1 srcPhaseCoord.L).all (·.2.fine) = true := by decide +kernel

end Small.PhaseCoordSrc
