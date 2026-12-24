import CallerBinary.Src
import Small.SrcKit
import Lang.LogicRefl
/-! Keys and callees of the program. -/
namespace Small.ChecksSrc
open Threshold Threshold.Processor
open Lang

theorem keys : (srcChecks.E ++ srcChecks.L ++ srcChecks.H).all (fun x => x.1 == key x.2.head.name) = true := by decide +kernel
theorem own : srcChecks.E.map (fun x => srcChecks.E.lookup x.1) = srcChecks.E.map fun x => some x.2 := by kernel_rfl
theorem calls : srcChecks.sites.map (fun q => (srcChecks.E.lookup (key q.head.name), srcChecks.L.lookup (key q.head.name))) =
    srcChecks.sites.map fun q => (none, some q) := by kernel_rfl
theorem inner : srcChecks.inners.map (fun q => srcChecks.H.lookup (key q.head.name)) = srcChecks.inners.map some := by kernel_rfl
theorem quiet : srcChecks.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true := by decide +kernel
theorem entries : srcChecks.E.map (·.2) = checksEntries := by kernel_rfl

end Small.ChecksSrc
