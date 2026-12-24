import CoordinatorBinary.Bin.PhaseCoordA64Data
import CoordinatorBinary.Src
import MoulinBinary.BinKit
/-! The check of the hash functions. -/
namespace Threshold.Processor.PhaseCoordA64
open Small
open Lang

theorem hfns : srcPhaseCoord.H.all (fun x => data.hfnOk srcPhaseCoord x.1) = true := by decide +kernel

end Threshold.Processor.PhaseCoordA64
