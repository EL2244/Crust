import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys15 : List Nat := [7664968663181127283, 116958107626867, 456867394101, 29941284058655865, 7664974207933964644, 116957972622437]
theorem fns15 : keys15.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
