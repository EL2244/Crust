import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys24 : List Nat := [7664970870911492460, 29941262399910194, 456867078514, 29941292464302132, 1962231699559439234163, 116958072764723, 116957939655031, 456867394098, 456867733860, 116958056249653, 456867394099, 7664954421020028270]
theorem fns24 : keys24.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
