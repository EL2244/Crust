import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys20 : List Nat := [29941284092213107, 29941292464305267, 7664973052687902068, 29941296826836299, 116957938806387, 116958140392299, 1784639540, 30229342934492526, 29941283822855019]
theorem fns20 : keys20.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
