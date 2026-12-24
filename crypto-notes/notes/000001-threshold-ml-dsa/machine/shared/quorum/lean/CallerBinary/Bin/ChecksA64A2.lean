import CallerBinary.Bin.ChecksA64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

def keys2 : List Nat := [27970916304645477, 120134115214578212201063781, 7160569924269208179, 27970971971449445, 7160568876465546596, 27970950379955556, 7160549059553879410, 7160563297268887143]
theorem fns2 : keys2.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksA64
