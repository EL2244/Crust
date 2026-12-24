import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

def keys2 : List Nat := [114759100818798, 116957938806387, 116957905514102, 125754098934116, 8241419511373784434, 32193083855171188, 491226493805, 1918859106]
theorem fns2 : keys2.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
