import CoordinatorProg.BatchCoordShipA
/-! The procedures of the printed coordinator of a batch, second part. -/
namespace Threshold.BatchCoordProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode
theorem fine2 : (part 4 linkL 2).all (·.fine) = true := by decide +kernel
theorem fine3 : (part 4 linkL 3).all (·.fine) = true := by decide +kernel
end Threshold.BatchCoordProg
