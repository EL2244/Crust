import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys33 : List Nat := [129834039282369599272218740, 116957955845750, 116957922414640, 1962233397248040070007, 116958124535411, 456867670903, 7664968714854691443, 29941232551688046, 1962230572641105897840, 7664955494677181555, 116958056249652, 456867537255, 29941283840553586, 29941241092402551, 116958206977907, 7664965356123546980]
theorem fns33 : keys33.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
