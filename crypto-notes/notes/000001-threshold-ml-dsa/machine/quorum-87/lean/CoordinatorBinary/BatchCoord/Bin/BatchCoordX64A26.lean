import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

def keys26 : List Nat := [1962233397261110310003, 7664954407949790514, 29941228055916132, 30504246711772275, 30504220941972595, 29941262399910193, 7664963174378993012, 29941228207760754, 116957939463217, 456867935597, 116958139868011, 116957955518324, 116957939463276, 116958090066037, 29941296876053605, 29941223861612132, 116958173688692, 456867670885]
theorem fns26 : keys26.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordX64
