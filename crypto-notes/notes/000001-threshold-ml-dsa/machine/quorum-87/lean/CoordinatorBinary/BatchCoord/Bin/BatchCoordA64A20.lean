import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Data
import CoordinatorBinary.BatchCoord.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

def keys20 : List Nat := [465457870189, 29941284007934069, 116958073287540, 29941283890490476, 29941296809342839, 456867738724, 29941284024708709, 116958072761957, 125754183086963, 116958005653092, 116957956304759, 7664968714854691443, 125754283746932, 29941228088945006, 119157028908134]
theorem fns20 : keys20.all (data.fnOk data.wide srcBatchCoord) = true := by decide +kernel

end Threshold.Processor.BatchCoordA64
