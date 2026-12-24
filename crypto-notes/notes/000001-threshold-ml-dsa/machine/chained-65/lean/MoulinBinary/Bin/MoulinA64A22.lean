import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys22 : List Nat := [7664954390770108792, 116958140135540, 7664963174381414757, 29941283940428659, 29941223811605619, 7022083123464793189, 456867275891, 7664970913744712561, 29941283991545653, 1962228602213590066790]
theorem fns22 : keys22.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
