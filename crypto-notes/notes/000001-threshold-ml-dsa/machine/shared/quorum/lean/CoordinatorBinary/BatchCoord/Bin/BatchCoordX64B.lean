import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of the hash functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

theorem hfns : srcBatchCoord.H.all (fun x => data.hfnOk srcBatchCoord x.1) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
