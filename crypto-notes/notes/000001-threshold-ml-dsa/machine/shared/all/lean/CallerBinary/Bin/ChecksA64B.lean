import CallerBinary.Bin.ChecksA64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of the hash functions. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

theorem hfns : srcChecks.H.all (fun x => data.hfnOk srcChecks x.1) = true := by decide +kernel

end Threshold.Processor.ChecksA64
