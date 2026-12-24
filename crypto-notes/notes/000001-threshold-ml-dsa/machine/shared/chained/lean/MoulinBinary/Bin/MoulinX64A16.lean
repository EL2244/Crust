import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys16 : List Nat := [29941292464302134, 1784639543, 29941236913761329, 1962230572641423814245, 29941228207170167, 116958173684068]
theorem fns16 : keys16.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
