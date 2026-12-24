import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys27 : List Nat := [1962230572640904375396, 29941283991545717, 29941241092402481, 7664952247632159095, 116957939655031, 456867733860, 29941283990631284, 29941284024708709, 7664972034496164979, 456867738724, 116958073022068]
theorem fns27 : keys27.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
