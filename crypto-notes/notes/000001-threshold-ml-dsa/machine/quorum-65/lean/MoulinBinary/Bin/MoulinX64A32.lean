import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys32 : List Nat := [30229342934295907, 456867737187, 116958072764722, 456866951028, 1751215206, 116957905515635, 29941236763684468, 29941228088945006, 116958140655992, 116958140982644, 29941283806210935, 116958139868279, 29941236779808884, 129834039282369599272218740, 29941300986602867]
theorem fns32 : keys32.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
