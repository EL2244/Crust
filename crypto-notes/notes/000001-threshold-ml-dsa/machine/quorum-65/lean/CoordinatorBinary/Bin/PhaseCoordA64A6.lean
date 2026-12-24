import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

def keys6 : List Nat := [125754300001125, 7664955494677181555, 7664956568436172132, 125754350335589, 32193027786040435, 116957939463217, 1650551916, 456866951028, 491226492012, 32193096622368116, 8241432722408435300, 2109802284379376283252, 7664971961716598131, 116958190663028, 116958139868011, 2109802276643855361380, 1650549611, 29941309576604004, 114759184840037]
theorem fns6 : keys6.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
