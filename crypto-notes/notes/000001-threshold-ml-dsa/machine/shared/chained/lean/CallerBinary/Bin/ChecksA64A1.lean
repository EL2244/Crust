import CallerBinary.Bin.ChecksA64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

def keys1 : List Nat := [27970972172776052, 7738700813193404262, 120134115214578212201063781, 1833105334416169071476]
theorem fns1 : keys1.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksA64
