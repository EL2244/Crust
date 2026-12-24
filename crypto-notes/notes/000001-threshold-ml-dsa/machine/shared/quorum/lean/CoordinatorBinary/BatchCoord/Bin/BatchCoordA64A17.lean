import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys17 : List Nat := [1962228602213590066790, 1784638263, 116957922157935, 116958057162087, 116958072760178, 29941283991545654, 29941271056901476, 29941283990631284, 29941283991545717, 29941262399910198, 7664970870911492460]
theorem fns17 : keys17.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
