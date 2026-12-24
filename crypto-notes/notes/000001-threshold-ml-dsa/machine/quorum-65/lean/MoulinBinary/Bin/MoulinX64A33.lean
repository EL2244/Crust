import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys33 : List Nat := [116957955845750, 116957922414640, 1962233397248040070007, 116958124535411, 456867670903, 7664968714854691443, 29941232551688046, 116958056249683, 7664955494677181555, 456867537255, 29941283840553586, 29941241092402551, 116958206977907, 7664965356123546980, 7664956568436172132, 29941300986670201]
theorem fns33 : keys33.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
