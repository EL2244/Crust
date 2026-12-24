import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

def keys5 : List Nat := [29941228156053869, 32193066508379500, 32193027785911411, 125754183086963, 114759066281061, 1918855023, 125754283746932, 32193079409010034, 32193027969739117, 32193100867857779, 125754014788716, 125754048340840, 1962233397248040070007, 32193100917600868, 114759083325556, 1768846452]
theorem fns5 : keys5.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
