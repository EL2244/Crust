import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys31 : List Nat := [29941283890490476, 116958090063461, 116958207242861, 116958056249653, 7664952166279246434, 29941228156053869, 7664968748979479863, 29941228290271596, 116958174345075, 116958206980971, 29941296809342839, 7664954390836636531, 1962232824363962231156, 7664968748979479864]
theorem fns31 : keys31.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
