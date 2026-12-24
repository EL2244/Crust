import Refine.MoulinMajorityFull.Proof.KeyShareKey
import Refine.MoulinMajorityFull.Proof.KeyShareParts
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games
attribute [local irreducible] pack unpack packT

structure KeyShareIs (X : Tables) (p : KeyShare) (r : Saved) : Prop where
  called : bytes p.«name».val = r.called
  committee : bytes p.committee.val = r.committee
  party : p.party.val = r.party
  key : KeyIs X p.key r.rho r.t
  origin : bytes p.origin.val = r.origin
  share : HoldsP p.share.val 2944 r.share
  shareQ : HoldsQ p.share_q.val 1280 r.share
  keys : bytes p.keys.val.val = r.keys

variable [X : MoulinMajority.Rust.Ext] {p : KeyShare} {r : Saved}
theorem keyShare_write_spec (h : KeyShareIs X.toTables p r) (fits : r.Fits) : p.write ⦃ y => bytes y.val = r.bytes X.toTables ⦄ := by
  have hs := fits.party
  have := Code.usize_big
  have room := fun (c : Bytes) (hc : c.length = 64) => lengths_room fits.committee.most (Saved.origin_le fits) (Saved.parts_lengths (X := X.toTables) fits hc)
  unfold KeyShare.write
  refine spec_bind (write_t_spec h.key) fun t ht => ?_
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, bind_tc_ok]
  refine spec_bind (Out.write_p (by rw [Code.deref_val]; exact h.share) (by decide)) fun s hs => ?_
  refine spec_bind (Out.write_q (by rw [Code.deref_val]; exact h.shareQ) (by decide)) fun q hq => ?_
  refine spec_bind (others_spec _ p.party (by rw [h.party]; omega) (by rw [Code.deref_val, ← bytes_length, h.keys, fits.keys, h.party]; omega)) fun o ho => ?_
  rw [Code.deref_val, h.party, h.keys] at ho
  simp only [Std.lift, bind_tc_ok, Committee.bytes, fips.PublicKey.impl.matrix, fips.Matrix.impl.rho]
  refine spec_bind (image_spec h.key) fun i hi => ?_
  have whole : ∀ l : Slice (Slice U8), l.val = [task.VERSION, p.«name».to_slice, alloc.vec.Vec.deref p.committee,
      (Array.make 1#usize [p.party]).to_slice, p.key.matrix.rho.to_slice, t.deref, i.to_slice, p.origin.deref,
      s.deref, q.deref, alloc.vec.Vec.deref o] → parts l.val = r.parts X.toTables := by
    intro l e
    rw [e, Saved.parts, Saved.others, ← h.key.rho, ← ht, ← h.called, ← h.committee, ← hi, ← h.origin, ← hs, ← hq, ← ho, ← h.party, le_byte]
    simp [parts, Array.make]
  have r1 := room (.replicate 64 0) (by simp)
  rw [roomOf_append] at r1
  refine spec_bind (encode_spec _ (by rw [whole _ (by simp [Array.make])]; omega)) fun y hy => ?_
  rw [whole _ (by simp [Array.make])] at hy
  refine spec_bind (closing_spec _ _) fun c hc => ?_
  have one : ∀ l : Slice (Slice U8), l.val = [c.to_slice] → parts l.val = [bytes c.val] := fun l e => by rw [e]; simp [parts]
  refine spec_bind (encode_spec _ (by rw [one _ (by simp [Array.make])]; simp [roomOf])) fun z hz => ?_
  rw [one _ (by simp [Array.make])] at hz
  have := room (bytes c.val) (by simp)
  have fit := encode_le_room (short_of_room (this.trans (by decide)))
  rw [encode_append, ← hy, ← hz] at fit
  refine spec_mono (secret_extend_spec _ _ (by ((try simp only [Code.nums] at *) <;> omega))) fun b hb => ?_
  rw [hb, bytes_append, Code.deref_val, hy, hz, ← encode_append, hc, Code.deref_val, hy, h.called]; rfl
theorem keyShare_reported_spec (h : KeyShareIs X.toTables p r) (fits : r.Fits) : p.reported ⦃ y => bytes y.val = (r.report X.toTables).write ⦄ := by
  unfold KeyShare.reported
  refine spec_bind (committee_hash_spec _) fun a ha => spec_bind (write_t_spec h.key) fun t ht => ?_
  simp only [Std.lift, bind_tc_ok, fips.PublicKey.impl.matrix, fips.Matrix.impl.rho, secret.Secret.Insts.CoreOpsDerefDeref.deref]
  have whole : ∀ l : Slice (Slice U8), l.val = [a.to_slice, p.«name».to_slice, p.key.matrix.rho.to_slice, t.deref, task.VERSION,
      p.origin.deref] → parts l.val = reportParts (r.report X.toTables) := by
    intro l e
    rw [e, reportParts, Saved.report, ← h.key.rho, ← ht, ← h.called, ← h.committee, ← h.origin, ← ha]
    simp [parts]
  refine spec_bind (encode_spec _ ?_) fun y hy => ?_
  · have := Saved.origin_le fits
    rw [whole _ (by simp [Array.make])]
    simp [roomOf, reportParts, Saved.report, packT_length, version_length, fits.called]
    omega
  step as ⟨v, hv⟩
  rw [hv, Code.deref_val, hy, whole _ (by simp [Array.make]), report_write]
end Refine.MoulinMajorityFull
