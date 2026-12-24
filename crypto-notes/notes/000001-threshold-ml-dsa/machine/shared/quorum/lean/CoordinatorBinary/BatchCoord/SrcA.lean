import CoordinatorBinary.BatchCoord.Src
import Small.SrcKit
import Lang.LogicRefl
/-! Keys and callees of the program. -/
namespace Small.BatchCoordSrc
open Threshold Threshold.Processor
open Lang

theorem keys : (srcBatchCoord.E ++ srcBatchCoord.L ++ srcBatchCoord.H).all (fun x => x.1 == key x.2.head.name) = true := by decide +kernel
theorem own : srcBatchCoord.E.map (fun x => srcBatchCoord.E.lookup x.1) = srcBatchCoord.E.map fun x => some x.2 := by kernel_rfl
theorem calls : srcBatchCoord.sites.map (fun q => (srcBatchCoord.E.lookup (key q.head.name), srcBatchCoord.L.lookup (key q.head.name))) =
    srcBatchCoord.sites.map fun q => (none, some q) := by kernel_rfl
theorem inner : srcBatchCoord.inners.map (fun q => srcBatchCoord.H.lookup (key q.head.name)) = srcBatchCoord.inners.map some := by kernel_rfl
theorem quiet : srcBatchCoord.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true := by decide +kernel
theorem entries : srcBatchCoord.E.map (·.2) = batchCoordEntries := by kernel_rfl

end Small.BatchCoordSrc
