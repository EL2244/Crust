import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys19 : List Nat := [1962230572640970830707, 29941283807196275, 29941283822855019, 1962228602213590066790, 29941292464305267, 7664964316439012708, 29941284092213107]
theorem fns19 : keys19.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
