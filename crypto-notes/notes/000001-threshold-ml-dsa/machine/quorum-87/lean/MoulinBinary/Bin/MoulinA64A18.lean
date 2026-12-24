import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys18 : List Nat := [116958124074350, 1962230572641089250672, 1784639538, 456867738481, 116957905514102, 129834039282660969853579380, 1962232837618097350003, 456867997029]
theorem fns18 : keys18.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
