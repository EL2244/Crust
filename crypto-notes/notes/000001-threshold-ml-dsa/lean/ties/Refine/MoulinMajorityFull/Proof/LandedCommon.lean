import Refine.MoulinMajorityFull.Proof.LandedIs
import Rust.MoulinMajorityFull.Funs.LinkReceived
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
variable {G : Setup}
variable {x : link.received.Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem common_loop_spec (h : LandedAt x t n kept fs common private') (hc : CommonFitsAt t fs common) (i : Usize)
    (hi : i.val ≤ fs.length) :
    link.received.Received.common_loop x i 0#usize 0#usize ⦃ r => r.1 = x ∧ r.2.val = formsSize (formsOf (commonAt t) (fs.take i.val)) ⦄ := by
  have hmax := h.short.1
  have hlen := h.fields.length_eq
  unfold link.received.Received.common_loop
  refine loop.spec_decr_nat (fun s => i.val - s.2.val) (fun s => s.2.val ≤ i.val ∧
    s.1.val = formsSize (formsOf (commonAt t) (fs.take s.2.val))) _ _ _ ?_ ⟨by simp, by simp [formsOf, formsSize]⟩
  rintro ⟨st, j⟩ ⟨a1, a2⟩
  unfold link.received.Received.common_loop.body
  dsimp only at *
  by_cases hj : j < i
  ·
    have hj' : j.val < fs.length := by scalar_tac
    have hjx : j.val < x.fields.val.length := hlen ▸ hj'
    have e := formsSize_take_succ (commonAt t) fs j.val hj'
    have le := formsSize_take_le (commonAt t) fs (j.val + 1)
    rw [hc] at le
    rw [if_pos hj]
    step as ⟨f, hf⟩
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have hF : FieldIs t n kept f fs[j.val] := hf ▸ h.fields.get hjx hj'
    step with field_common_in_spec h.group h.small h.ok hF (h.vecs_two (hf ▸ List.getElem_mem _)).1 as ⟨v, hv⟩
    have hv' : Shaped v.deref.val (commonAt t fs[j.val]) := by simpa [alloc.vec.Vec.deref] using hv
    step with Shaped.len_spec hv' (by show 8 * formsSize _ ≤ _; omega) as ⟨m, hm⟩
    have hroom : st.val + m.val ≤ Usize.max := by rw [a2, hm]; show _ + formsSize _ ≤ _; omega
    step as ⟨st', hst⟩
    step as ⟨j', hj2⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hj2, e, hst, a2, hm]; rfl
  ·
    simp only [hj, if_false, spec_ok]
    exact ⟨trivial, by rw [a2]; congr 3; scalar_tac⟩

theorem landed_common_at (h : LandedAt x t n kept fs common private') (hc : CommonFitsAt t fs common) (i : Usize)
    (hi : i.val < fs.length) : x.common i ⦃ s => bytes s.val = bytesOf (commonAt t) fs i.val common ⦄ := by
  have hmax := h.short.1
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  have e := formsSize_take_succ (commonAt t) fs i.val hi
  have le := formsSize_take_le (commonAt t) fs (i.val + 1)
  rw [hc] at le
  have hcl : x.reply.common.val.val.length = common.length := by rw [← h.bytesC]; simp [bytes]
  unfold link.received.Received.common
  step with common_loop_spec h hc i hi.le as ⟨x', st, hx', hst⟩
  subst hx'
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨f, hf⟩
  have hF : FieldIs t n kept f fs[i.val] := hf ▸ h.fields.get hix hi
  step with field_common_in_spec h.group h.small h.ok hF (h.vecs_two (hf ▸ List.getElem_mem _)).1 as ⟨v, hv⟩
  have hv' : Shaped v.deref.val (commonAt t fs[i.val]) := by simpa [alloc.vec.Vec.deref] using hv
  step with Shaped.len_spec hv' (by show 8 * formsSize _ ≤ _; omega) as ⟨m, hm⟩
  have hsz : sizeOf' (commonAt t fs[i.val]) = formsSize (commonAt t fs[i.val]) := rfl
  rw [hsz] at hm
  have hroom : m.val ≤ s.length := by
    have : s.length = x'.reply.common.val.length - st.val := by assumption
    rw [this]; simp only [alloc.vec.Vec.length] at *; rw [hcl]; omega
  step as ⟨s1, hs1⟩
  rw [hs1, hs, ← h.bytesC, bytesOf, fieldForms_eq _ _ _ hi, ← hst, ← hm]
  simp [List.slice, bytes, List.map_take, List.map_drop]
@[step] theorem landed_common_spec (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common) (i : Usize)
    (hi : i.val < fs.length) : x.common i ⦃ s => bytes s.val = bytesOf (·.common t) fs i.val common ⦄ :=
  bytesOf_commonAt h.plain i.val common ▸ landed_common_at h.toLandedAt (hc.at h.plain) i hi
end Refine.MoulinMajorityFull
