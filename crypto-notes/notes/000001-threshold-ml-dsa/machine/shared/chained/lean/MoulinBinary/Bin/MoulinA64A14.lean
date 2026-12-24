import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys14 : List Nat := [29941228207170167, 29941262399924590, 29941292464302134, 29941241092006961, 29941283940557669, 29941284007408491]
theorem fns14 : keys14.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
