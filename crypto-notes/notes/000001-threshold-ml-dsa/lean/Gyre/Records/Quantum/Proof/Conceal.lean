import Gyre.Records.Quantum.Proof.ConcealTop
import Gyre.Records.Quantum.Proof.HideCount
import Gyre.Records.Quantum.Proof.KeptDeal
import Gyre.Records.Quantum.Proof.ShiftDeal
import Gyre.Records.Quantum.Proof.ShiftDrive
import Gyre.Records.Quantum.Proof.ShiftStep
import Gyre.Records.Quantum.Proof.ShiftTestTop
/-! # Games 0 and 1 are near: the keys are hidden at one in 2 ^ 256 -/
namespace Gyre.Records.Typed.Lifted
theorem hidesKeys : HidesKeys := hidesKeys_of kept (driveSim_of (stepSim testSim)) dealSim
theorem conceals : Conceals := conceals_of hidesKeys
end Gyre.Records.Typed.Lifted
