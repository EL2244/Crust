import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys21 : List Nat := [7664968748979479863, 456867080564, 116958174345075, 116957955845750, 29941236763684468, 29941228088945006, 7664968748979479864, 116958139868279, 29941283806210935, 119157230757220, 1962233397248040070007, 116957939463276, 116957905515635, 1962233397261110310003, 116957922414640, 7664954407949790514, 116958140982644]
theorem fns21 : keys21.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
