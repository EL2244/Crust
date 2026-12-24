import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys23 : List Nat := [116958005653092, 29941292464302132, 116957956304759, 116958073287540, 29941284007934069, 116958073940327, 29941283890490476, 116958056249653, 7664952166279246434, 7664968748979479863, 29941228290271596, 116958174345075, 116958206980971]
theorem fns23 : keys23.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
