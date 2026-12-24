import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys21 : List Nat := [29941283823383667, 29941219483346277, 29941262399910194, 1962230572640904375396, 29941283991545717, 7664952247632159095, 116957939655031, 29941236696049780, 456867733860, 29941283990631284, 29941284024708709]
theorem fns21 : keys21.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
