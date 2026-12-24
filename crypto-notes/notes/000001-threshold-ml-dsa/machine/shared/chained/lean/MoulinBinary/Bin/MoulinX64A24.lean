import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys24 : List Nat := [116958072764723, 129834039282660969853579380, 116957972624499, 1784639540, 502330596759635609481331, 29941283856671084, 29941223811605619, 7664970870911492460, 7664954390770108792]
theorem fns24 : keys24.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
