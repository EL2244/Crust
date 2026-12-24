import Refine.NunatakCores.Proof.Keygen.Finish
import Refine.NunatakCores.Proof.Keygen.Safe
import Refine.SeedEngine.Proof.Run
import Refine.SeedEngine.Proof.Relay
/-! # The claims on key generation, from the claim on its program -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

variable [X : nunatak_cores.Ext]
theorem engine : Engine := ⟨joins_holds, takesReplies_holds, finishes_holds, sendsMessages_holds, takesGifts_holds, tells_holds⟩
theorem starts_of (h : Programs) : Starts := fun W p k o g fresh hk few => new_spec W p k o g fresh hk few (h W p k.terms).1
theorem hosting_of (h : Programs) : Hosting := fun W => by
  refine ⟨fun p t setup => ?_, fun g P x H => ?_⟩
  · unfold keygen.Host.new
    refine spec_bind (h W p t).1 fun r hr => ?_
    cases r with
    | Err e => simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; exact hr
    | Ok a =>
      obtain ⟨P, L⟩ := a
      simp only [Roots.branch_ok, bind_tc_ok, Std.uncurry_apply_pair, spec_ok, true_and]
      exact ⟨P, ⟨hr, rfl⟩, .none, fun _ e => nomatch e⟩
  · have ok := ((h W _ _).2 P _ H.plan.1).1.plain
    exact ⟨host_round W Batch.Proof.relays_holds H ok, host_group W Batch.Proof.relays_holds H ok⟩
omit X
theorem steps_of (h : ∀ [nunatak_cores.Ext], Programs) : Steps := fun W _ _ A L _ P _ H =>
  have ok := ((h W _ _).2 P _ H.plan.1).1
  ⟨waits_spec W engine ok H, fun b => ⟨fun _ _ _ hk e => step_spec W engine ok A L hk b H e, fun _ e => finish_spec W engine ok H b e⟩⟩
theorem safe_of (h : ∀ [nunatak_cores.Ext], Programs) : Safe := fun W _ aes g P x₀ x H h0 hx b => by
  obtain ⟨ok, flow, -⟩ := (h W _ _).2 P _ H.plan.1
  have F := H.plan.1.facts
  have hj : g.me.val < g.profile.n.val := H.plan.1.2.1.1 ▸ H.plan.2
  have st : Started aes P g.me.val x := by
    induction hx with
    | start => exact ⟨fun w hw => (H.waiting.2 w hw).1, fun y hy => by rw [h0] at hy; cases hy⟩
    | step x k b a _ hk me e ih => exact (step_fine W F hj ok flow hk me ih b).2 a e
  exact ⟨fun k hk => step_free W F hj hk st b, finish_fine W F hj ok st b⟩

end Refine.NunatakCores.Keygen
