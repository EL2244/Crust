import CoordinatorProg.BatchCoordShipA
/-! The procedures of the printed coordinator of a batch, each on its own text. -/
namespace Threshold.BatchCoordProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode
theorem fine0 : (part 4 linkL 0).all (·.fine) = true := by decide +kernel
theorem fine1 : (part 4 linkL 1).all (·.fine) = true := by decide +kernel
end Threshold.BatchCoordProg
