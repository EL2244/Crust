import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys29 : List Nat := [29941301054172514, 29941241092006961, 456867738724, 29941292631815283, 29941283940428659, 116958072761957, 116957923010917, 29941292464302135, 116957921767539, 456867394099, 456867394098, 29941314156590181]
theorem fns29 : keys29.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
