import Refine.MoulinMajorityFull.Proof.LandedEntry
import Refine.MoulinMajorityFull.Proof.LandedPieces
import Refine.MoulinMajorityFull.Proof.StreamHash
open Common _root_.Rust MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.link.received moulin_majority_full.link.received.Received.impl moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
variable {G : Setup}
variable {x : Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem each_field_spec (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) (count : Usize)
    (hl : held.val.length ≤ count.val) (he : ∀ e ∈ held.val, e.val = []) :
    each_field held count ⦃ r => r.val.length = count.val ∧ ∀ e ∈ r.val, e.val = [] ⦄ := by
  unfold each_field each_field_loop
  refine loop.spec_decr_nat (fun s => count.val - s.val.length) (fun s => s.val.length ≤ count.val ∧ ∀ e ∈ s.val, e.val = [])
    _ _ _ ?_ ⟨hl, he⟩
  rintro s ⟨a1, a2⟩
  unfold each_field_loop.body
  by_cases hs : s.len < count
  · rw [if_pos hs]
    have : s.val.length < count.val := by simpa using hs
    step as ⟨s', hs'⟩
    refine ⟨by simp [hs']; omega, ?_, by simp [hs']; omega⟩
    intro e he'
    rw [hs'] at he'
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact a2 e he'
    · rfl
  · simp only [hs, if_false, spec_ok]
    exact ⟨by simp at hs; omega, a2⟩

theorem landed_count_at (h : LandedAt x t n kept fs common private') : x.count ⦃ r => r.val = fs.length ⦄ := by
  unfold Received.count
  simp only [spec_ok, alloc.vec.Vec.len_val]
  exact h.fields.length_eq
@[step] theorem landed_count_spec (h : LandedIs x t n kept fs common private') : x.count ⦃ r => r.val = fs.length ⦄ :=
  landed_count_at h.toLandedAt

theorem landed_field_at (h : LandedAt x t n kept fs common private') (i : Usize) (hi : i.val < fs.length) :
    x.field i ⦃ r => r = x.fields.val[i.val]'(h.fields.length_eq ▸ hi) ∧ FieldIs t n kept r fs[i.val] ⦄ := by
  unfold Received.field
  have hi' : i.val < x.fields.val.length := h.fields.length_eq ▸ hi
  step as ⟨r, hr⟩
  exact ⟨hr, hr ▸ h.fields.get hi' hi⟩
@[step] theorem landed_field_spec (h : LandedIs x t n kept fs common private') (i : Usize) (hi : i.val < fs.length) :
    x.field i ⦃ r => r = x.fields.val[i.val]'(h.fields.length_eq ▸ hi) ∧ FieldIs t n kept r fs[i.val] ⦄ :=
  landed_field_at h.toLandedAt i hi

@[step] theorem landed_quorum_spec (x : Received) : quorum x ⦃ r => r = x.quorum.val ⦄ := by
  unfold quorum
  simp [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]

@[step] theorem landed_held_spec (x : Received) (i : Usize) (hi : i.val < x.held.val.length) :
    Received.impl.held x i ⦃ r => r.val = (x.held.val[i.val]).val ⦄ := by
  unfold Received.impl.held
  step as ⟨v, hv⟩
  subst hv; simp [alloc.vec.Vec.deref]

@[step] theorem landed_values_p_spec (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common) (i : Usize)
    (hi : i.val < fs.length) {m : ℕ} (hf : fieldForms (·.common t) fs i.val = [([(false, m)], 0)]) :
    x.values Moulin_majority_fullFieldScalar i ⦃ r => HoldsP r.val m (unpack [(false, m)] (bytesOf (·.common t) fs i.val common)) ⦄ := by
  have hmax := h.short.1
  unfold Received.values
  step with landed_common_spec h hc i hi as ⟨s, hs⟩
  have hl : s.val.length = Form.size [(false, m)] := by
    have e1 := congrArg List.length hs
    simp only [bytes, List.length_map] at e1
    rw [e1, bytesOf_length _ _ _ hi _ hc, ← fieldForms_eq (·.common t) _ _ hi, hf]; simp [formsSize]
  have hsl : s.val.length ≤ common.length := by
    have e1 := congrArg List.length hs
    simp only [bytes, List.length_map] at e1
    rw [e1, bytesOf]; simp
  refine spec_mono (Bits.read_p s hl (by omega)) fun r hr => ?_
  rw [← hs]; exact hr
theorem landed_values_p_at (h : LandedAt x t n kept fs common private') (hc : CommonFitsAt t fs common) (i : Usize)
    (hi : i.val < fs.length) {m : ℕ} (hf : fieldForms (commonAt t) fs i.val = [([(false, m)], 0)]) :
    x.values Moulin_majority_fullFieldScalar i ⦃ r => HoldsP r.val m (unpack [(false, m)] (bytesOf (commonAt t) fs i.val common)) ⦄ := by
  have hmax := h.short.1
  unfold Received.values
  step with landed_common_at h hc i hi as ⟨s, hs⟩
  have hl : s.val.length = Form.size [(false, m)] := by
    have e1 := congrArg List.length hs
    simp only [bytes, List.length_map] at e1
    rw [e1, bytesOf_length _ _ _ hi _ hc, ← fieldForms_eq (commonAt t) _ _ hi, hf]; simp [formsSize]
  have hsl : s.val.length ≤ common.length := by
    have e1 := congrArg List.length hs
    simp only [bytes, List.length_map] at e1
    rw [e1, bytesOf]; simp
  refine spec_mono (Bits.read_p s hl (by omega)) fun r hr => ?_
  rw [← hs]; exact hr

@[step] theorem landed_values_q_spec (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common) (i : Usize)
    (hi : i.val < fs.length) {m : ℕ} (hf : fieldForms (·.common t) fs i.val = [([(true, m)], 0)]) :
    x.values field.Fq.Insts.Moulin_majority_fullFieldScalar i ⦃ r => HoldsQ r.val m (unpack [(true, m)] (bytesOf (·.common t) fs i.val common)) ⦄ := by
  have hmax := h.short.1
  unfold Received.values
  step with landed_common_spec h hc i hi as ⟨s, hs⟩
  have hl : s.val.length = Form.size [(true, m)] := by
    have e1 := congrArg List.length hs
    simp only [bytes, List.length_map] at e1
    rw [e1, bytesOf_length _ _ _ hi _ hc, ← fieldForms_eq (·.common t) _ _ hi, hf]; simp [formsSize]
  have hsl : s.val.length ≤ common.length := by
    have e1 := congrArg List.length hs
    simp only [bytes, List.length_map] at e1
    rw [e1, bytesOf]; simp
  refine spec_mono (Bits.read_q s hl (by omega)) fun r hr => ?_
  rw [← hs]; exact hr

@[step] theorem landed_at_spec (fields : alloc.vec.Vec wire.Field) (reply : link.Reply) (place : Usize) (crew : alloc.sync.Arc quorum.Quorum) :
    Received.«at» fields reply place crew ⦃ r => r.fields = fields ∧ r.reply = reply ∧ r.place = place ∧
      r.quorum = crew ∧ r.held.val.length = fields.val.length ∧ ∀ e ∈ r.held.val, e.val = [] ⦄ := by
  unfold Received.«at»
  have hn := each_field_spec (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec U8))) (alloc.vec.Vec.len fields)
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])
  step with hn as ⟨hd, h1, h2⟩
  exact ⟨by simpa using h1, h2⟩

theorem each_field_spec' (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) (count : Usize) :
    each_field held count ⦃ r => r.val.take held.val.length = held.val ∧
      r.val.length = max held.val.length count.val ∧ ∀ e ∈ r.val.drop held.val.length, e.val = [] ⦄ := by
  unfold each_field each_field_loop
  refine loop.spec_decr_nat (fun s => count.val - s.val.length) (fun s => s.val.take held.val.length = held.val ∧
      held.val.length ≤ s.val.length ∧ s.val.length ≤ max held.val.length count.val ∧
      ∀ e ∈ s.val.drop held.val.length, e.val = []) _ _ _ ?_ ⟨by simp, le_rfl, le_max_left _ _, by simp⟩
  rintro s ⟨a1, a2, a3, a4⟩
  unfold each_field_loop.body
  by_cases hs : s.len < count
  · rw [if_pos hs]
    have : s.val.length < count.val := by simpa using hs
    step as ⟨s', hs'⟩
    refine ⟨?_, by simp [hs']; omega, by simp [hs']; omega, ?_, by simp [hs']; omega⟩
    · rw [hs', List.take_append_of_le_length a2, a1]
    · intro e he'
      rw [hs', List.drop_append_of_le_length a2] at he'
      simp only [List.mem_append, List.mem_singleton] at he'
      rcases he' with he' | rfl
      · exact a4 e he'
      · simp [alloc.vec.Vec.new]
  · simp only [hs, if_false, spec_ok]
    simp at hs
    refine ⟨a1, ?_, a4⟩
    rcases le_total held.val.length count.val with hc | hc
    · rw [max_eq_right hc] at a3 ⊢; omega
    · rw [max_eq_left hc] at a3 ⊢; omega

@[step] theorem landed_of_coordinator_spec (fields : alloc.vec.Vec wire.Field) (common : alloc.sync.Arc (alloc.vec.Vec U8))
    (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) (crew : alloc.sync.Arc quorum.Quorum) :
    Received.of_coordinator fields common held crew ⦃ r => r.fields = fields ∧ r.reply.common = common ∧
      r.reply.private.val = [] ∧ r.reply.round.val = 0 ∧ r.place.val = 0 ∧ r.quorum = crew ∧
      r.held.val.take held.val.length = held.val ∧ r.held.val.length = max held.val.length fields.val.length ∧
      ∀ e ∈ r.held.val.drop held.val.length, e.val = [] ⦄ := by
  unfold Received.of_coordinator
  step with each_field_spec' as ⟨hd, h1, h2, h3⟩
  rw [link.Reply.Insts.CoreDefaultDefault.default]
  simp only [bind_tc_ok, alloc.sync.Arc.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    spec_ok]
  refine ⟨trivial, trivial, by simp [alloc.vec.Vec.new], by simp [core.default.DefaultUsize.default]; rfl, by simp, trivial, h1,
    by simpa using h2, h3⟩

variable [X : MoulinMajority.Rust.Ext]

theorem landed_digest_at (h : LandedAt x t n kept fs common private') (before : Array U8 64#usize) :
    x.digest before ⦃ r => r = arr 64#usize (X.hashOf "view" [bytes before.val, common]) ⦄ := by
  unfold Received.digest
  have sp : Spells (Rust.toStr "view") "view" := spells_toStr "view" (by decide +kernel)
  step*
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*
  rw [r_post, s2_post, s_post, ← h.bytesC]
  simp [parts, Array.make, Array.to_slice, alloc.vec.Vec.deref]
@[step] theorem landed_digest_spec (h : LandedIs x t n kept fs common private') (before : Array U8 64#usize) :
    x.digest before ⦃ r => r = arr 64#usize (X.hashOf "view" [bytes before.val, common]) ⦄ :=
  landed_digest_at h.toLandedAt before

end Refine.MoulinMajorityFull
