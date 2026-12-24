import Refine.FrazilRobust.Witness.Staged.Party
import Refine.FrazilRobust.Witness.Staged.Office
/-! States in the middle of lists and of an audit that fit. -/
namespace Refine.FrazilRobust.Proof
open Staging

theorem staged_holds : Staged := by
  intro W p r
  obtain ⟨h, hh, rfl⟩ := holder_met W p r
  obtain ⟨M, hM, rfl, x⟩ := memory_met hh
  obtain ⟨s, hs⟩ := source_met r
  obtain ⟨S, hS, -⟩ := signers_met r hh.holds.share.me
  have o := office_fits hh.holds.share.group hh.holds.keys.1.valid hh.holds.keys.2.1 hS hs
  exact ⟨⟨M, hM, rfl, x⟩, _, _, _, _, _, rfl, o.1, o.2, rfl, (course_opened r).ge⟩

end Refine.FrazilRobust.Proof
