import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys10 : List Nat := [1784639539, 456868065395, 119157213457765, 1962230572640870822509, 7664957693885641803]
theorem fns10 : keys10.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
