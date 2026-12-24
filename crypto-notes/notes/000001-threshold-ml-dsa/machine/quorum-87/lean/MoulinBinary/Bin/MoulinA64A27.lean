import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys27 : List Nat := [29941301054172514, 29941219483346277, 29941236696049780, 1962232841934739698539, 116958073940327, 7664952166279246434, 129834039282369599272218740, 29941283806605939, 116957921767539, 29941284007934069, 29941314156590181, 29941228156053869, 116958207242861, 29941296758090869]
theorem fns27 : keys27.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
