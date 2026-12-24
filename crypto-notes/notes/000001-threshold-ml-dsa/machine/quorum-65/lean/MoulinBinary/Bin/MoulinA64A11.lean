import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys11 : List Nat := [7664957693885641803, 7664968731984228462, 7664968688782763379, 29941292464106617, 1962232560511186072173]
theorem fns11 : keys11.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
