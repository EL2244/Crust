import Rust.MoulinMajorityFull.Funs.Key
import Rust.Std.DefaultsSpec
open moulin_majority_full
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.MoulinMajorityFull

@[step] theorem afresh_spec : key.afresh ⦃ _ => True ⦄ := by
  unfold key.afresh
  simp

theorem keyVec_extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem keySecret_extend_spec {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (keyVec_extend_spec _ hc v s h) fun _ e => by simpa using e) fun _ e => e
theorem joined_spec {F : Type} (inst : field.Scalar F)
    (hc : ∀ x, inst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x) (first «then» : Slice F)
    (h : first.val.length + «then».val.length ≤ Usize.max) :
    key.joined inst first «then» ⦃ r => (show alloc.vec.Vec F from r).val = first.val ++ «then».val ⦄ := by
  unfold key.joined
  step as ⟨i2, hi2⟩
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (keySecret_extend_spec _ hc _ _ (by simp [alloc.vec.Vec.with_capacity])) fun v hv => ?_
  refine spec_mono (keySecret_extend_spec _ hc _ _ (by simp at hv; simp [hv, alloc.vec.Vec.with_capacity]; omega)) fun r hr => ?_
  simp_all [alloc.vec.Vec.with_capacity]
theorem copied_spec {F : Type} (inst : field.Scalar F)
    (hc : ∀ x, inst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x) (values : Slice F) :
    key.copied inst values ⦃ r => (show alloc.vec.Vec F from r).val = values.val ⦄ := by
  unfold key.copied
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_mono (keySecret_extend_spec _ hc _ _ (by simp [alloc.vec.Vec.with_capacity])) fun r hr => ?_
  simp_all [alloc.vec.Vec.with_capacity]

end Refine.MoulinMajorityFull
