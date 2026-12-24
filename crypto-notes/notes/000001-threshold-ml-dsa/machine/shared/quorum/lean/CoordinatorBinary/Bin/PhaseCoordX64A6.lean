import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

def keys6 : List Nat := [32193027969739117, 491226492012, 114759083325556, 125754350335589, 1962233397248040070007, 32193100917600868, 125754048340840, 7664955494677181555, 32193096622368116, 125754014788716, 7664956568436172132, 116957939463217, 2109802276643855361380, 116958139868011, 116958190663028, 1768846452]
theorem fns6 : keys6.all (data.fnOk data.wide srcPhaseCoord) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
