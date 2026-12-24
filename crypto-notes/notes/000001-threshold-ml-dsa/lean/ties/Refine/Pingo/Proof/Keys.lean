import Refine.Pingo.Proof.Keys.Certify
/-! # Key generation -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem did_spec [Keys] (desc : Slice U8) : keygen.digest desc ⦃ r => bytes r.val = didOf (bytes desc.val) ⦄ := by
  unfold keygen.digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (Kg.hash_spec "pingo/key-description" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  simpa [didOf] using Kg.digest64_spec hy
theorem loads : Loads := fun _ hC hw ht => ⟨⟨Kg.enrol_spec hC, did_spec⟩, fun d x c =>
  ⟨fun kid => (Kg.verify_does hC hw ht d x c kid []).mono fun
      | .Ok _, .ok _, _, q => q.1 | .Err _, .error _, _, q => q | .Ok _, .error _, _, q => q | .Err _, .ok _, _, q => q,
    Kg.load_runs hC hw ht d x c⟩⟩
open Glaze (Runs) in
theorem heads : Heads := fun x => by
  have err {T δ : Type} {Q : T → δ → Prop} (e : Abort) : Runs (ok (.Err e : core.result.Result T Abort)) (some (.error e)) (Res Q) := Runs.ok rfl
  unfold keygen.named headed
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  simp only [run_bind, run_pure, Option.bind_eq_bind, Option.bind_some, Kg.record_eq, bind_tc_ok]
  refine (number_reads hr).bind (fun i r1 i' s1 _ ⟨hi, li⟩ h1 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hi
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (Kg.take_at h1 8224#usize 8224 (by simp)).bind (fun a r2 a' s2 _ ha h2 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with Kg.kid_spec a as ⟨k, hk⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  exact Runs.ok (show (_, _, _) = _ by rw [hk, ← hv])
theorem generates : Generates := fun _ hC hw ht => ⟨Kg.Stands, Kg.start_runs hC hw, fun _ _ _ x h => Kg.reply_runs hC hw ht h x⟩

end Refine.Pingo
