import MoulinProg.ShipCalls
/-! The names in the C text of the printed program, first part of the evaluation. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf
def cKeys : List Nat := C.outerKeys tableL linkL JCode.shipped
theorem cGood0 : (part 4 allL 0).all (C.good cKeys) = true := by decide +kernel
theorem cGood1 : (part 4 allL 1).all (C.good cKeys) = true := by decide +kernel
end Threshold.MoulinProg
