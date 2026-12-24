import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

def keys2 : List Nat := [8241419511373784434, 125754284467568, 114759100818798, 116957905514102, 125754098934116, 32193083855171188, 1918859106, 116957938806387]
theorem fns2 : keys2.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
