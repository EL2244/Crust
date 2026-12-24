import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys30 : List Nat := [29941279746975086, 116958174345075, 116958206980971, 29941296809342839, 116958258099564, 29941228088945006, 7664954390836636531, 1962232824363962231156, 7664968748979479864, 30229342934295907, 116958056249715, 456867737187, 116958072764722, 456866951028]
theorem fns30 : keys30.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
