import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys11 : List Nat := [1962229723771152196709, 29941258372015973, 1962230572640870822509, 456867870062, 7664957693885641803]
theorem fns11 : keys11.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
