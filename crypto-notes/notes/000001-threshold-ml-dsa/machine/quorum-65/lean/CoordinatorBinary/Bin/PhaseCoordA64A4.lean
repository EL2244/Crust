import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

def keys4 : List Nat := [491226690917, 540110681561771100890468, 8241412970122798450, 125754014789220, 32193100917599851, 8241428328707482996, 125754233414507, 1751215206, 125754266971751, 125754166309748, 116958207242861, 29941228156053869, 32193066508379500]
theorem fns4 : keys4.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
