import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys16 : List Nat := [456867737463, 456866948724, 29941266861942641, 116957972624499, 116958140135540, 29941223811605619, 29941241092006961, 456867275891, 7664970913744712561, 29941283991545653]
theorem fns16 : keys16.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
