import CallerBinary.Bin.ChecksA64Data
import CallerBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

def keys3 : List Nat := [426803098990, 109261491891813, 27970971989861747, 109261625848692, 120134132942424238744298852, 7160553457347817063, 109261391622765, 27970950614901605, 27970997860003431, 27970959153652581, 7160568811839710580, 2341385144927743778329071561570917, 109261592950643, 7160569911619904868]
theorem fns3 : keys3.all (data.fnOk data.wide srcChecks) = true := by decide +kernel

end Threshold.Processor.ChecksA64
