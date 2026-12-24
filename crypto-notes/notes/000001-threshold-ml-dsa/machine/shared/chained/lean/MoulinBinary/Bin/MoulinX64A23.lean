import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys23 : List Nat := [1962232837618097350003, 7664972017600651620, 116958139872115, 116958140135540, 1962232560511269304691, 116958073679463, 456867275891, 456867737463, 29941266861942641]
theorem fns23 : keys23.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
