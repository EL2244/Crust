import Coordinator.FFin
import Coordinator.FRun
import Coordinator.FMark
import Coordinator.JLaidP
import CoordinatorProg.Serve
import Moulin.Fits
/-! The end theorems on findings and on names that must come. -/
namespace Threshold.Moulin.Out
theorem F.firsts : F.Firsts fun o x z => RPf.Keep o x z.1.toArray z.2.toArray := fun _ _ s _ s' _ _ W V i hi => by
  have H := W.fix.hd
  have G := V.fix.hd
  have w : s.S.length = s'.S.length := H.nums.2.2.2.2.1.symm.trans G.nums.2.2.2.2.1
  obtain ⟨u, hu, rfl⟩ := H.pos hi
  have x := W.partySlots.2.2 u hu
  have y := V.partySlots.2.2 u (w ▸ hu)
  rw [show s'.at u = s.at u from Fin.ext ((G.place u (w ▸ hu)).symm.trans (H.place u hu))] at y
  exact RPf.opt_eq (x.flags.have'.1.symm.trans y.flags.have'.1) x.ok.m1 (w ▸ y.ok.m1) fun t ht => (x.data.m1 t ht).symm.trans (y.data.m1 t (w ▸ ht))
noncomputable def reductionD := F.reduceD JCode.entry fits
/-- **A phase that fails with more than 2f good holders leaves a name, a late holder or a claim, and claims are true.** -/
theorem finds : Finds JCode.entry JCode.coordinator JCode.claims reductionD := F.finds_of (room_eq ▸ JPf.refines) laid RPf.serves_keep F.firsts F.found
/-- **False lengths and entries off the lists are named.** -/
theorem brands : Marks JCode.coordinator := F.marks_of RPf.serves_keep
end Threshold.Moulin.Out
