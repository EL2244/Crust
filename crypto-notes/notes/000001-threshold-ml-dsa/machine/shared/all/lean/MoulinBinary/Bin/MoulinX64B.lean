import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of the hash functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

theorem hfns : srcMoulin.H.all (fun x => data.hfnOk srcMoulin x.1) = true := by decide +kernel

end Threshold.Processor.MoulinX64
