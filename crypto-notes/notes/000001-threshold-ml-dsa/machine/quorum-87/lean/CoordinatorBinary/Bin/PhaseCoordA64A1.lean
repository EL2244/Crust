import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

def keys1 : List Nat := [32193083804574052, 125754199603316, 114758898510956, 116958107626867, 114759183723365, 491226493805]
theorem fns1 : keys1.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
