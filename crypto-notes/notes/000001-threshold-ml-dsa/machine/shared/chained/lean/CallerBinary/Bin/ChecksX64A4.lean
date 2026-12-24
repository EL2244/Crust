import CallerBinary.Bin.ChecksX64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksX64
open Small
open Lang

def keys4 : List Nat := [426802439544, 109261474855283, 109261525186676, 109261508669029, 7160568876230669427, 109261609263411, 1667198053, 27970911994208620, 109261391228005, 109261608807781, 426802836845, 109261676835428, 109261341290617, 27970971971448933, 545219998435105577201253, 545146210335135408615282]
theorem fns4 : keys4.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksX64
