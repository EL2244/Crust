import CoordinatorBinary.Src
import Small.SrcKit
import Lang.LogicRefl
/-! Keys and callees of the program. -/
namespace Small.PhaseCoordSrc
open Threshold Threshold.Processor
open Lang

theorem keys : (srcPhaseCoord.E ++ srcPhaseCoord.L ++ srcPhaseCoord.H).all (fun x => x.1 == key x.2.head.name) = true := by decide +kernel
theorem own : srcPhaseCoord.E.map (fun x => srcPhaseCoord.E.lookup x.1) = srcPhaseCoord.E.map fun x => some x.2 := by kernel_rfl
theorem calls : srcPhaseCoord.sites.map (fun q => (srcPhaseCoord.E.lookup (key q.head.name), srcPhaseCoord.L.lookup (key q.head.name))) =
    srcPhaseCoord.sites.map fun q => (none, some q) := by kernel_rfl
theorem inner : srcPhaseCoord.inners.map (fun q => srcPhaseCoord.H.lookup (key q.head.name)) = srcPhaseCoord.inners.map some := by kernel_rfl
theorem quiet : srcPhaseCoord.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true := by decide +kernel
theorem entries : srcPhaseCoord.E.map (·.2) = phaseCoordEntries := by kernel_rfl

end Small.PhaseCoordSrc
