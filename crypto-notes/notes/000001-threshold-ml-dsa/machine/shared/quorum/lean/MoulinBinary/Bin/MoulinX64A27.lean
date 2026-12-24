import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys27 : List Nat := [7664974208050749804, 1784638263, 29941309576607077, 1962231699559439234163, 29941292632335716, 29941228089205611, 116957922157935, 29941283823383667, 7022083123464793189, 116958140392299]
theorem fns27 : keys27.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
