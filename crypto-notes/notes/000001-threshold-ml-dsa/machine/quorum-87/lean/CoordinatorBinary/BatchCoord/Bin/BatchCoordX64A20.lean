import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys20 : List Nat := [116958057162087, 116958072760178, 7664970913744712561, 29941262399910198, 29941271056901476, 29941284109380979, 1784638263, 1962231699559439234163, 116957922157935, 29941283823383667]
theorem fns20 : keys20.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
