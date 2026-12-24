import Refine.SeedEngineFirm.Proof.Builder.Imports
import Refine.SeedEngineFirm.Proof.Builder.Code
import Refine.SeedEngineFirm.Proof.Builder.Built
import Refine.SeedEngineFirm.Proof.Builder.Closes
import Refine.SeedEngineFirm.Proof.Builder.Grown
import Refine.SeedEngineFirm.Proof.Builder.Ranged
/-! # The claims on the builder of firm programs -/
namespace Refine.SeedEngineFirm.Builder

theorem Built.facts (c n) (h : Built c n) : Code.Facts c n :=
  have S := h.sound
  ⟨S.firm, S.small, S.even.hides, S.modes.1, S.ruled, fun x y => List.map_eq_nil_iff.1 ((S.rest x).tallies.batch y)⟩
theorem firstCalls_holds : FirstCalls := Code.firstCalls_of Built.facts
theorem laterCalls_holds : LaterCalls := Code.laterCalls_of Built.facts
theorem firmCalls_holds : FirmCalls := Code.firmCalls_of Built.facts
theorem finishes_holds : Finishes := Code.finishes_of Built.facts
theorem closes_holds : Closes := Closing.closes fun _ _ => Built.sound
theorem grown_holds : Grown :=
  ⟨fun _ h _ hP => let ⟨_, S, _, hc⟩ := h.sound; grown_ok S S.grow hc hP, fun P c n h _ => grown_later P c n h⟩
theorem keeps_holds : Keeps := keeps

end Refine.SeedEngineFirm.Builder
