import Lang.CNames
import Lang.LogicRefl
import OnProgram.Entry
import Lang.ShipKit
/-! The names in the C text of the printed program, first part of the evaluation. -/
namespace MlDsa.OnProgram
open MlDsa.Lang MlDsa.Lang.Kit
def cKeys : List Nat := C.outerKeys ((tabs shipped).map (·.2)) (procs shipped) shipped
theorem cGood0 : (share (procs shipped ++ shipped) 0).all (C.good cKeys) = true := by decide +kernel
theorem cGood1 : (share (procs shipped ++ shipped) 1).all (C.good cKeys) = true := by decide +kernel
end MlDsa.OnProgram
