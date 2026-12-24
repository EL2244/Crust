import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys22 : List Nat := [116958140982644, 7664955494677181555, 1962232824363962231156, 116958140655992, 116957939463217, 7664965356123546980, 29941296876053605, 29941228207760754, 29941262399910193, 456867537255, 456866951028, 456867935597, 456867670903, 7664963174378993012, 30504220941972595, 7664954407949790513, 29941236779808884, 1962230572641105897840, 116957922685541]
theorem fns22 : keys22.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
