import OnBinary.Src
import Small.SrcKit
import Lang.LogicRefl
/-! Keys and callees of the program. -/
open MlDsa MlDsa.Processor
namespace Small.BinSrc
open Lang

theorem keys : (srcBin.E ++ srcBin.L ++ srcBin.H).all (fun x => x.1 == key x.2.head.name) = true := by decide +kernel
theorem own : srcBin.E.map (fun x => srcBin.E.lookup x.1) = srcBin.E.map fun x => some x.2 := by kernel_rfl
theorem calls : srcBin.sites.map (fun q => (srcBin.E.lookup (key q.head.name), srcBin.L.lookup (key q.head.name))) =
    srcBin.sites.map fun q => (none, some q) := by kernel_rfl
theorem inner : srcBin.inners.map (fun q => srcBin.H.lookup (key q.head.name)) = srcBin.inners.map some := by kernel_rfl
theorem quiet : srcBin.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true := by decide +kernel
theorem entries : srcBin.E.map (·.2) = binEntries := by kernel_rfl

end Small.BinSrc
