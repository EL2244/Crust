import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys8 : List Nat := [29941228206646899, 456868065395, 29941275284763730, 502331533809744530206311]
theorem fns8 : keys8.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
