import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys31 : List Nat := [116957905515635, 29941236763684468, 116958140655992, 116958140982644, 29941283806210935, 116958139868279, 29941236779808884, 129834039282369599272218740, 116957955845750, 116957922414640, 1962233397248040070007, 456867670903, 7664968714854691443, 29941232551688046, 1962230572641105897840]
theorem fns31 : keys31.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
