import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys32 : List Nat := [7664954390836636531, 1962232824363962231156, 7664968748979479864, 30229342934295907, 456867737187, 116958072764722, 456866951028, 116957905515635, 29941236763684468, 116958140655992, 116958140982644, 29941283806210935, 116958139868279, 29941300986602867, 29941236779808884]
theorem fns32 : keys32.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
