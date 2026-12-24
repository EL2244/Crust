import CallerBinary.Bin.ChecksA64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

def keys2 : List Nat := [109261391622765, 426803098990, 109261491891813, 120134132942424238744298852, 7160553457347817063, 7160563297268887143, 27970997860003431, 27970950379955556, 27970959153652581, 27970916304645477, 7160568876465546596, 7160568811839710580, 2341385144927743778329071561570917, 7160569924269208179]
theorem fns2 : keys2.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksA64
