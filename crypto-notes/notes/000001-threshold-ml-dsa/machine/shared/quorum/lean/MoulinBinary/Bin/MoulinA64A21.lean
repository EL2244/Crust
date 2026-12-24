import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys21 : List Nat := [456867737463, 1962232560511269304691, 116958190461292, 456866948724, 116958190464612, 29941266861942641, 29941228089205611, 116958073679463, 116957972624499]
theorem fns21 : keys21.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
