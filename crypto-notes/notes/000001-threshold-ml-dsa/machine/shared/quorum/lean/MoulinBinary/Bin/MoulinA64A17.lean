import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys17 : List Nat := [1962230572640970830707, 29941241092402550, 29941279829878643, 29941275284763723, 29941292632206948, 7664952170306171749, 116958190661495]
theorem fns17 : keys17.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
