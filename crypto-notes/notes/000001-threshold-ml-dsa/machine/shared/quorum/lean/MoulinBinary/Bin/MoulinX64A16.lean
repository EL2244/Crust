import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys16 : List Nat := [29941228207170167, 116958173684068, 7664968731984228401, 29941284058655865, 29941275284763723, 1784638258]
theorem fns16 : keys16.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
