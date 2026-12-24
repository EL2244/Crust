import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys15 : List Nat := [7664968731984228400, 29941284091553651, 7664968688782763379, 29941292464302134, 1784639543]
theorem fns15 : keys15.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
