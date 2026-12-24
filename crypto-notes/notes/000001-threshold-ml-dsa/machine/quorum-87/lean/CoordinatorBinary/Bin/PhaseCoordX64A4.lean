import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

def keys4 : List Nat := [32193079576718963, 125754232891762, 491226690917, 7022083123464793189, 8241412970122798450, 125754217096558, 32193027785911411, 125754183086963, 32193066508379500, 125754283746932, 125754166309748]
theorem fns4 : keys4.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
