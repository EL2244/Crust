import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys17 : List Nat := [29941284109380981, 502331389692383234847341, 1962230572640970830707, 29941241092402550, 29941279829878643, 29941275284763723, 1784639538]
theorem fns17 : keys17.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
