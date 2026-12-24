import Refine.MoulinMajorityFull.Proof.Task
open MoulinMajority
open _root_.Rust
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow
open Common (Bytes Dig)

theorem task_write_spec (t : task.Task) (h : t.parties.val.length < 2 ^ 20) : t.write ⦃ r => bytes r.val = encode (asked t).parts ⦄ := by
  unfold task.Task.write
  refine spec_bind (parts_spec t h) fun p hp => ?_
  refine spec_bind (encode_owned_spec _ ?_) fun e he => ?_
  · rw [Code.deref_val, hp.1]
    have : (if kindNo t.kind = 3 then widened (nats t.parties.val) else counted (nats t.parties.val)).length < 2 ^ 22 := by
      split <;> simp only [widened_length, counted_length, nats_length] <;> omega
    obtain ⟨k, _, r, s, x, y, z, _, _⟩ := t
    simp only [asked, Asked.parts] at this ⊢
    split at this <;> cases k <;> cases x <;> cases y <;> cases z <;> simp [roomOf, version_length, *] <;> omega
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, Code.deref_val, he, Code.deref_val, hp.1]
end Refine.MoulinMajorityFull
