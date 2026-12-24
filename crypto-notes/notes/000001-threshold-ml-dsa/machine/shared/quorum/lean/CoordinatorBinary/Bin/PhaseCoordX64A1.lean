import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

def keys1 : List Nat := [32193083804574052, 116958107626867, 114758898510956, 114759183723365, 125754199603316, 125754284467568]
theorem fns1 : keys1.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
