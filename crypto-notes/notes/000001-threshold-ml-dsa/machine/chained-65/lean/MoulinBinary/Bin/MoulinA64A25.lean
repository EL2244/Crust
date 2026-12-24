import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys25 : List Nat := [7664952247632159095, 29941292631815283, 29941292464302135, 29941283823383667, 29941284109380979, 29941283856671084, 116958056249654, 29941241092402481, 7664972034496164979, 29941301054172514, 1962230572640904375396, 29941219483346277, 1962232841934739698539]
theorem fns25 : keys25.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
