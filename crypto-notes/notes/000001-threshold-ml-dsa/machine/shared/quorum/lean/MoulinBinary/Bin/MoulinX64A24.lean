import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys24 : List Nat := [29941241092402483, 116958140135540, 1962232560511269304691, 116958073679463, 456867275891, 456867737463, 29941266861942641, 116958072764723, 116958174345016]
theorem fns24 : keys24.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
