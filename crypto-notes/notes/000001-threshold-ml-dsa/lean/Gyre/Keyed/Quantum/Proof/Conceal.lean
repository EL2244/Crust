import Gyre.Keyed.Quantum.Proof.ConcealTop
import Gyre.Keyed.Quantum.Proof.HideCount
import Gyre.Keyed.Quantum.Proof.ShiftDeal
import Gyre.Keyed.Quantum.Proof.ShiftDrive
import Gyre.Keyed.Quantum.Proof.ShiftStep
import Gyre.Keyed.Quantum.Proof.ShiftTestTop
/-! # Games 0 and 1 are near: the keys are hidden at one in 2 ^ 256 -/
namespace Gyre.Keyed.Typed.Lifted
theorem hidesKeys : HidesKeys := hidesKeys_of (driveSim_of (stepSim testSim)) dealSim
theorem conceals : Conceals := conceals_of hidesKeys
end Gyre.Keyed.Typed.Lifted
