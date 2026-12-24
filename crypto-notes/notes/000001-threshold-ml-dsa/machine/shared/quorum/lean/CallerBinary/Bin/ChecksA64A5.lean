import CallerBinary.Bin.ChecksA64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

def keys5 : List Nat := [109261391228005, 426802836845, 109261676835428, 109261341290617, 27970971971448933, 27970941856346996, 426802309492, 545219998435105577201253, 545146210335135408615282]
theorem fns5 : keys5.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksA64
