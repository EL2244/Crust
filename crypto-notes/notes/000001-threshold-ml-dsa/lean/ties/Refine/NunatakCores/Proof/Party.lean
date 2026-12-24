import Refine.NunatakCores.Proof.Party.Sign
import Refine.NunatakCores.Proof.Party.Approve
import Refine.NunatakCores.Proof.Party.Batches
import Refine.NunatakCores.Proof.Party.Once
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

theorem signing_holds : Signing := fun W =>
  ⟨fun _ A b h => ⟨approve_spec W A b h, withdraw_spec h, fun _ _ e => sign_spec W h A b e⟩, fun _ _ _ => flying_inj⟩
theorem reports_holds : Reports := fun P h => by
  refine ⟨rfl, rfl, by simp [Party.held], fun hb => ?_⟩
  have d := h.row.digits
  have hw : ∀ a ∈ P.pool.attempts.val, a.data.w.val ≠ [] := fun a ha c => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have := (h.opened hi).2.2.1.w.1
    simp [c] at this
  unfold Party.held_bytes
  simp only [formEq_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun w : Usize => w.val = if P.share.group.profile.form = .Exact then 23 else P.share.group.profile.middle.val + 4) ?_ fun w e => ?_
  · by_cases c : P.share.group.profile.form = .Exact
    · simp [c]
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      exact spec_mono (Usize.add_spec (by scalar_tac)) fun _ e => e
  · rw [← e] at hb ⊢
    exact counts_holds.2 P.pool w hw hb

end Refine.NunatakCores
