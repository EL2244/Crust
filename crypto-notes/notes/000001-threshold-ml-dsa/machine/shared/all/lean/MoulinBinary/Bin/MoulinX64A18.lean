import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys18 : List Nat := [502331389692383234847341, 456867394101, 116958124074350, 116958140790132, 29941292632206948, 7664974207933964644, 29941262399924590]
theorem fns18 : keys18.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
