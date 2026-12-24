import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys28 : List Nat := [29941301054172514, 29941292631815283, 29941283940428659, 29941292464302135, 116957921767539, 456867394099, 7664958759070360946, 456867394098, 29941314156590181, 29941283806605939, 116958056249654, 1962232841934739698539]
theorem fns28 : keys28.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
