import Refine.FrazilLarge.Proof.Joined.Runs
import Refine.FrazilLarge.Proof.Coordinator
import Refine.FrazilLarge.Proof.Facts
/-! # The coordinator's calls on batches return -/
noncomputable section
namespace Refine.FrazilLarge.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)

theorem plan_returns (W : Words64) (plans : Plans) {p : Profile} (h : Seated p) (o : Order) :
    ∃ x, batch.plan p o = .ok x ∧ ∀ G, x = .Ok G → LargeEngine.Formed G := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists ((plans W).1 p o h)
  unfold batch.plan
  rcases r with ⟨w, G⟩ | _ <;> simp only [e, bind_tc_ok, branchOk, branchErr, fromErr]
  · exact ⟨_, rfl, fun _ c => by cases c; exact hr.2.1⟩
  · exact ⟨_, rfl, fun _ c => nomatch c⟩
theorem body_length {k : Profile} (h : Listed k) (o : Order) (s : Seat) : (bodyOf k o s).length < 2 ^ 56 := by
  have := h.seated.setLength_le
  unfold bodyOf
  split_ifs <;> simp <;> omega

theorem desks [X : frazil.Ext] (plans : Plans) : Desks := fun hX c m fit small live hm => by
  have := Fact.mk hX.words
  have row := fit.fixed.1.row
  have next : Seated c.next := fit.fit.parts.1.seated row
  obtain ⟨request, batch, -⟩ := Desk.batches_holds hX c m fit small
  refine ⟨fun o => (plan_returns hX.words plans next o).imp fun x h => ⟨h.1, fun G e q hq => ?_⟩,
    fun w hw => ?_, fun o => ?_, ?_⟩
  · exact (relay_new (h.2 G e) q hq).imp fun y g => ⟨g.1, fun r e => (g.2 r e).formed⟩
  · obtain ⟨x, r, e, h⟩ := (live w hw).round m hm
    exact ⟨x, r, e, h.formed⟩
  · have same {e} (h : Coordinator.request c o m ⦃ r c' => r = .Err e ∧ c' = c ⦄) :
        Coordinator.request c o m ⦃ _ c' => Desk.FitDesk c' ∧ ∀ w ∈ c'.work, Relaying w.1 ⦄ :=
      spec_mono h fun ⟨_, _⟩ h => h.2 ▸ ⟨fit, live⟩
    specialize request o
    split at request
    · exact same request
    rename_i s es
    split at request
    swap; · exact same request
    obtain ⟨q, -, -, body, -, h⟩ := request
    obtain ⟨γ, -, rfl⟩ := Option.map_eq_some_iff.1 es
    obtain ⟨x, e, hx⟩ := plan_returns hX.words plans next o
    specialize h x e
    rcases x with G | _
    swap; · exact same h
    obtain ⟨y, e, hy⟩ := relay_new (hx G rfl) q (by rw [← bytes_length, body]; exact body_length row ..)
    refine spec_mono (h y e fun r e => (hy r e).formed) fun ⟨_, c'⟩ ⟨_, g⟩ => ⟨g.1, ?_⟩
    have := congrArg Desk.Board.work g.2.1
    rcases y with r | _
    · intro w hw
      cases this.symm.trans hw
      exact hy r rfl
    · exact (show c'.work = c.work from this) ▸ live
  · split at batch
    · exact spec_mono batch fun ⟨_, _⟩ h => h.2 ▸ ⟨fit, live⟩
    rename_i r w e
    obtain ⟨x, r', e', h⟩ := (live _ e).round m hm
    refine spec_mono (batch x r' e' h.formed) fun ⟨_, c'⟩ ⟨g, _⟩ => ⟨g.1, fun w hw => ?_⟩
    cases (congrArg Desk.Board.work g.2.1).symm.trans hw
    exact h

end Refine.FrazilLarge.Joined
