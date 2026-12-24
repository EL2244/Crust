import MoulinBinary.Src
import Small.SrcKit
import Lang.LogicRefl
/-! Keys and callees of the program. -/
namespace Small.MoulinSrc
open Threshold Threshold.Processor
open Lang

theorem keys : (srcMoulin.E ++ srcMoulin.L ++ srcMoulin.H).all (fun x => x.1 == key x.2.head.name) = true := by decide +kernel
theorem own : srcMoulin.E.map (fun x => srcMoulin.E.lookup x.1) = srcMoulin.E.map fun x => some x.2 := by kernel_rfl
theorem calls : srcMoulin.sites.map (fun q => (srcMoulin.E.lookup (key q.head.name), srcMoulin.L.lookup (key q.head.name))) =
    srcMoulin.sites.map fun q => (none, some q) := by kernel_rfl
theorem inner : srcMoulin.inners.map (fun q => srcMoulin.H.lookup (key q.head.name)) = srcMoulin.inners.map some := by kernel_rfl
theorem quiet : srcMoulin.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true := by decide +kernel
theorem entries : srcMoulin.E.map (·.2) = moulinEntries := by kernel_rfl

end Small.MoulinSrc
