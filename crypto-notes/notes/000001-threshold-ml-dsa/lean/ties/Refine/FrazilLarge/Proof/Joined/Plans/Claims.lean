import Refine.FrazilLarge.Proof.Joined.Plans.Keygen
import Refine.FrazilLarge.Proof.Batch
import Refine.FrazilLarge.Proof.Keygen
/-! # Plans return, and the engine takes them -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
open frazil_large
open frazil_large.profile (Profile)
open Joined (firstOuts secondOuts outsOf)
variable {p : Profile}

variable [W : Fact Words64]
theorem layout_ok (hp : Seated p) (o) : if Bounded o ∧ (Loads o → p.absent) then
    ∃ x, batch.layout p o = ok (.Ok x) ∧ Joined.Laid p x.2 x.1.val (outsOf p o) else batch.layout p o = ok (.Err .Order) := by
  obtain ⟨k, hk, -⟩ := spec_imp_exists (Frazil.Tables.Proof.laws_holds .Three)
  have e := (Script.layouts_holds W.out k hk p o hp).1
  split
  · rename_i c
    obtain ⟨w, P, e', l⟩ := layout hp hk c.1 c.2
    obtain ⟨_ | _, a, b⟩ := of_map (e.trans e') <;> cases b
    exact ⟨_, a, l⟩
  · rw [Script.layout, if_neg ‹_›] at e
    obtain ⟨_ | _, a, b⟩ := of_map e <;> cases b
    exact a
theorem first_ok (hp : Listed p) : ∃ x, keygen.first p = ok (.Ok x) ∧ firstOuts p x.1 x.2 := by
  obtain ⟨e0, s0⟩ := start hp.seated.valid (by have := hp.seated.sizes; omega)
  obtain ⟨w, P, d, e, f, t, g, r⟩ := ends (first hp rfl s0 (by omega))
  exact ⟨(w, P), by rw [(Generation.programs_holds W.out p hp).1, e0, bind_tc_ok, e], ⟨f, t, outs g r.1⟩, r.2⟩
theorem second_ok (hp : Listed p) : ∃ x, keygen.second p = ok (.Ok x) ∧ secondOuts p x.1.val x.2 := by
  obtain ⟨e0, s0⟩ := start hp.seated.valid (by have := hp.seated.sizes; omega)
  obtain ⟨w, P, d, e, f, t, g, r⟩ := ends (second hp rfl s0 (by omega))
  have e' := (Generation.programs_holds W.out p hp).2
  rw [e0, bind_tc_ok, e] at e'
  obtain ⟨_ | _, a, b⟩ := of_map e' <;> cases b
  exact ⟨_, a, f, t, outs g r⟩

omit W in
theorem plans : Joined.Plans := fun W => by
  haveI : Fact Words64 := ⟨W⟩
  refine ⟨fun p o hp => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · have := layout_ok hp o
    split at this
    · obtain ⟨x, e, l⟩ := this
      exact Build.of_eq e ⟨‹_ ∧ _›.1, l⟩
    · exact Build.of_eq this rfl
  · obtain ⟨x, e, l⟩ := first_ok hp; exact Build.of_eq e l
  · obtain ⟨x, e, l⟩ := second_ok hp; exact Build.of_eq e l
omit W in
theorem accepts : Joined.Accepts := fun W => by
  haveI : Fact Words64 := ⟨W⟩
  refine ⟨fun p o hp ho hl => ?_, fun p hp => ⟨(first_ok hp).imp fun _ a => a.1, (second_ok hp).imp fun _ a => a.1⟩⟩
  have := layout_ok hp o
  rw [if_pos ⟨ho, hl⟩] at this
  exact this.imp fun _ a => a.1

end Refine.FrazilLarge.Plans
