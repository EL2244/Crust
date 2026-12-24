import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys26 : List Nat := [1962232846379847216243, 29941284109380979, 1784638263, 1962231699559439234163, 116957922157935, 29941283823383667, 7022083123464793189, 116958140392299, 1962230572640904375396, 29941219483346277]
theorem fns26 : keys26.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
