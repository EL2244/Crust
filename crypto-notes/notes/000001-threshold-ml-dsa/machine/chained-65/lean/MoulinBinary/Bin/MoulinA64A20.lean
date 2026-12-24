import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys20 : List Nat := [29941284092213107, 29941241092402483, 29941296826836299, 502330596759635609481331, 116957938806387, 7664973052687902068, 116958140392299, 30229342934492526, 116958190461292]
theorem fns20 : keys20.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
