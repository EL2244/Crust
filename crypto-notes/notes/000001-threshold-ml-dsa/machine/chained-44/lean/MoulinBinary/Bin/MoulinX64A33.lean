import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys33 : List Nat := [29941241141883752, 456867935597, 116958139868011, 1962231975549726319993, 1768846452, 116957989664108, 1962232542871738218085, 456867015539, 116957955518324, 116957939463276, 448445445235, 116958090066034, 116958090066037, 7664971961716598131, 29941223861612132, 116958173688692, 456867670885, 7664963174379251047]
theorem fns33 : keys33.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
