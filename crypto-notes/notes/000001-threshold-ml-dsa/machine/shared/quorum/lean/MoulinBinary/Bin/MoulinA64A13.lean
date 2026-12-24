import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys13 : List Nat := [7664971982956553587, 29941228207170167, 29941262399924590, 29941292464302134, 29941283923522405, 29941284007408491]
theorem fns13 : keys13.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
