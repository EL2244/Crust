import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

def keys3 : List Nat := [125754232891762, 8241434960237388651, 456867737463, 32193096740271717, 125754032087404, 7022083123464793189, 29941309576607077, 114759168189808, 32193079576718963, 491227606903]
theorem fns3 : keys3.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
