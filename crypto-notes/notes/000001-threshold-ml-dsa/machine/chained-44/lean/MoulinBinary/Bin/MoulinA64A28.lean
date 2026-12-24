import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys28 : List Nat := [116958056249652, 456867080564, 116958174345075, 29941271157433716, 116957955845750, 29941236763684468, 7664968748979479864, 116958139868279, 29941283806210935, 29941232551688046, 116957939463276, 1962233397248040070007, 116957905515635, 1962233397261110310003, 1768846452, 116957922414640, 7664954407949790514]
theorem fns28 : keys28.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
