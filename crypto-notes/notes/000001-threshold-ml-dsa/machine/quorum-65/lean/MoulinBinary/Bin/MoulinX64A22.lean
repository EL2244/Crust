import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys22 : List Nat := [1784639538, 116957938806377, 29941296826836299, 116958190461292, 7664973052687902068, 29941283991545653, 116958139871860, 116958190464612]
theorem fns22 : keys22.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
