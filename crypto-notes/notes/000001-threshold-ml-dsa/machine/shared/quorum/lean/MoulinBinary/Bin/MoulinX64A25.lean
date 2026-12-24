import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys25 : List Nat := [1784639540, 1962233954717833458547, 129834039282660969853579380, 116957972624499, 29941283856671084, 29941223811605619, 7664970870911492460, 116958057162087, 116958072760178]
theorem fns25 : keys25.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
