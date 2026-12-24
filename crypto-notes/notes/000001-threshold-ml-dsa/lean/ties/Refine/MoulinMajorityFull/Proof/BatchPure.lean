import Refine.MoulinMajorityFull.Proof.OnlinePure
import Rust.MoulinMajorityFull.Funs.Batch
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem past_spec {share : Slice field.Fp} {n : ℕ} {sv : ℕ → Moulin.Fp} (hs : Tab IsP share.val n sv) (first : Usize)
    (hf : first.val < n) :
    batch.past share first ⦃ r => Tab IsP r.val (n - first.val) (fun j => sv (first.val + j)) ⦄ := by
  unfold batch.past
  have hlt : share.len > first := by simp [Slice.len, hs.1]; scalar_tac
  dsimp only
  rw [if_pos hlt]
  step as ⟨s, hsv⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone s (fun _ _ => rfl)) fun v hv => ?_
  unfold secret.Secret.new
  simp only [spec_ok]
  have e : v.val = share.val.drop first.val := by subst hv; exact hsv
  rw [e]
  have := hs.drop first.val
  simpa using this
end Refine.MoulinMajorityFull.Batch
