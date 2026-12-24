import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys26 : List Nat := [116958073022068, 116958073940327, 7664952166279246434, 29941283806605939, 116957921767539, 30229342934298484, 129834039282369599272218740, 116958258099564, 116958090063461, 29941279746975086, 29941314156590181, 116958073287540, 29941284007934069, 29941296809342839]
theorem fns26 : keys26.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
