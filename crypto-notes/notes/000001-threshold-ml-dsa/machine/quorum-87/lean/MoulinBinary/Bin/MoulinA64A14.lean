import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys14 : List Nat := [7664968663181127283, 116958107626867, 456867394101, 29941284058655865, 456866755437, 502330596759635609481331]
theorem fns14 : keys14.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
