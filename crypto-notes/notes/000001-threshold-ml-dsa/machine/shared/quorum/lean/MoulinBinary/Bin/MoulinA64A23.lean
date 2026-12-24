import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys23 : List Nat := [29941309576607077, 29941283991545653, 1962233954717833458547, 1962228602213590066790, 29941241092402483, 116958139871860, 29941292632335716, 1784638263, 116957922157935, 116958140789620]
theorem fns23 : keys23.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
