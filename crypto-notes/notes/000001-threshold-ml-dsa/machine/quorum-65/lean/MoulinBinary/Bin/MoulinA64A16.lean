import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys16 : List Nat := [29941284091553651, 116958173684068, 7664968731984228400, 29941284109380981, 502331389692383234847341, 502330596759635609481331, 116957922413360]
theorem fns16 : keys16.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
