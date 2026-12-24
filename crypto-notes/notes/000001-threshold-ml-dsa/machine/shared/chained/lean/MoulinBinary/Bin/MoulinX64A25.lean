import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys25 : List Nat := [116958057162087, 116958072760178, 456867078514, 7664954421020028270, 30229342934492526, 7664970913744712561, 456867997029, 29941262399910198, 29941271056901476, 7664963174381414757]
theorem fns25 : keys25.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
