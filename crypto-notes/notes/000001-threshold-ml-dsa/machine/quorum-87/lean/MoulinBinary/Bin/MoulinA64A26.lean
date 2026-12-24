import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys26 : List Nat := [7664952247632159095, 29941292631815283, 1751215206, 29941292464302135, 116957923010917, 29941283823383667, 29941228290271596, 116958174345016, 29941284109380979, 29941283856671084, 116958056249654, 1962230572640904375396]
theorem fns26 : keys26.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
