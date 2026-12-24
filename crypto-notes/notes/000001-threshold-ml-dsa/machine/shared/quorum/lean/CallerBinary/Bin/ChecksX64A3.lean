import CallerBinary.Bin.ChecksX64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksX64
open Small
open Lang

def keys3 : List Nat := [7160563297268887143, 426803098990, 109261491891813, 27970971989861747, 120134132942424238744298852, 109261625848692, 7160553457347817063, 109261391622765, 27970997860003431, 27970950614901605, 2341385144927743778329071561570917]
theorem fns3 : keys3.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksX64
