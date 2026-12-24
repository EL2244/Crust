import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys29 : List Nat := [116958174345075, 29941271157433716, 116957955845750, 29941236763684468, 29941228088945006, 7664968748979479864, 116958139868279, 29941283806210935, 29941232551688046, 116957939463276, 1962233397248040070007, 116957905515635, 116958124535411, 1962233397261110310003, 1768846452, 116957922414640, 29941300986602867]
theorem fns29 : keys29.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
