import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys16 : List Nat := [29941283822855019, 1962228602213590066790, 29941284092213107, 456866948724, 29941236913761329, 456867738481, 29941283991545654]
theorem fns16 : keys16.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
