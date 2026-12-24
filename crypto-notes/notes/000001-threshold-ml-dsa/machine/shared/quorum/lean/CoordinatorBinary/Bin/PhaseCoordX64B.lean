import CoordinatorBinary.Bin.PhaseCoordX64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of the hash functions. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

theorem hfns : srcPhaseCoord.H.all (fun x => data.hfnOk srcPhaseCoord x.1) = true := by decide +kernel

end Threshold.Processor.PhaseCoordX64
