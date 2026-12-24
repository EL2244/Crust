import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys13 : List Nat := [7664955477396834670, 29941236913761329, 1784639542, 1784639543, 1962230572641423814245, 7664971982956553587]
theorem fns13 : keys13.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
