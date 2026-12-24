import CallerBinary.Bin.ChecksX64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksX64
open Small
open Lang

def keys2 : List Nat := [1833105334416169071476, 109261391622765, 426803098990, 109261491891813, 120134132942424238744298852, 7160553457347817063, 27970997860003431, 7160563297268887143, 2341385144927743778329071561570917, 27970950379955556]
theorem fns2 : keys2.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksX64
