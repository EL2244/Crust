import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

def keys5 : List Nat := [125754014789220, 1918855023, 1751215206, 116958207242861, 32193101136293491, 29941228156053869, 125754266971751, 8241428328707482996, 114759066281061, 125754233414507, 32193079409010034, 456866951028, 32193100867857779, 125754300001125]
theorem fns5 : keys5.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
