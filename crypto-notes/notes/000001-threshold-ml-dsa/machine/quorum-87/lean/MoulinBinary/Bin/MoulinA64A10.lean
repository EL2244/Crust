import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys10 : List Nat := [29941258372015973, 1962230572640870822509, 456867870062, 1962230572641423814245, 7664957693885641803]
theorem fns10 : keys10.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
