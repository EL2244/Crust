import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

def keys3 : List Nat := [456867737463, 125754032087404, 32193096740271717, 114759168189808, 491227606903, 8241434960237388651, 29941309576607077, 32193100917599851, 540110681561771100890468]
theorem fns3 : keys3.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
