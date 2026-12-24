import Refine.MoulinMajorityFull.Proof.LandedIs
import Rust.MoulinMajorityFull.Funs.LinkReceived
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
variable {G : Setup}
variable {x : link.received.Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem private_loop_spec (h : LandedAt x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (pr : Slice U8) (hpr : bytes pr.val = private')
    (i : Usize) (hi : i.val ≤ fs.length) :
    link.received.Received.private_loop x.fields x.place x.quorum i pr 0#usize 0#usize ⦃ r =>
      r.val = formsSize (formsOf (privateForms t j) (fs.take i.val)) ⦄ := by
  obtain ⟨hpl, hje⟩ := party_of hj
  have hmax := h.short.2
  have hlen := h.fields.length_eq
  have hprl : pr.val.length = private'.length := by rw [← hpr]; simp [bytes]
  unfold link.received.Received.private_loop
  refine loop.spec_decr_nat (fun s => i.val - s.2.val) (fun s => s.2.val ≤ i.val ∧
    s.1.val = formsSize (formsOf (privateForms t j) (fs.take s.2.val))) _ _ _ ?_ ⟨by simp, by simp [formsOf, formsSize]⟩
  rintro ⟨st, k⟩ ⟨a1, a2⟩
  unfold link.received.Received.private_loop.body
  dsimp only at *
  by_cases hk : k < i
  ·
    have hk' : k.val < fs.length := by scalar_tac
    have hkx : k.val < x.fields.val.length := hlen ▸ hk'
    have e := formsSize_take_succ (privateForms t j) fs k.val hk'
    have le := formsSize_take_le (privateForms t j) fs (k.val + 1)
    rw [hp] at le
    rw [if_pos hk]
    step as ⟨f, hf⟩
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have hF : FieldIs t n kept f fs[k.val] := hf ▸ h.fields.get hkx hk'
    step with field_private_in_spec h.gok h.group h.small h.ok hF x.place hpl (h.vecs_two (hf ▸ List.getElem_mem _)).2 as ⟨v, hv⟩
    have hv' : Shaped v.deref.val (privateForms t j fs[k.val]) := by
      rw [privateForms, ← hje]; simpa [alloc.vec.Vec.deref] using hv.1
    have hsz : sizeOf' (privateForms t j fs[k.val]) = formsSize (privateForms t j fs[k.val]) := rfl
    step with Shaped.len_spec hv' (by rw [hsz]; omega) as ⟨m, hm⟩
    rw [hsz] at hm
    have hst : st.val ≤ pr.len.val := by rw [Slice.len_val]; show st.val ≤ pr.val.length; omega
    step as ⟨d, hd⟩
    rw [if_pos (by scalar_tac)]
    have hroom : st.val + m.val ≤ Usize.max := by omega
    step as ⟨st', hst'⟩
    step as ⟨k', hk2⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hk2, e, hst', a2, hm]
  ·
    simp only [hk, if_false, spec_ok]
    rw [a2]; congr 3; scalar_tac

theorem landed_private_at (h : LandedAt x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (i : Usize) (hi : i.val < fs.length) :
    x.private i ⦃ s => bytes s.val = bytesOf (privateForms t j) fs i.val private' ⦄ := by
  obtain ⟨hpl, hje⟩ := party_of hj
  have hmax := h.short.2
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  have e := formsSize_take_succ (privateForms t j) fs i.val hi
  have le := formsSize_take_le (privateForms t j) fs (i.val + 1)
  rw [hp] at le
  unfold link.received.Received.«private»
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  set pr := x.reply.private.slice
  have hpr' : bytes pr.val = private' := h.bytesP
  have hprl : pr.val.length = private'.length := by rw [← hpr']; simp [bytes]
  step with private_loop_spec h hj hp pr hpr' i hi.le as ⟨st, hst⟩
  have hix' : i.val < x.fields.slice.val.length := by rw [show x.fields.slice.val = x.fields.val from rfl]; exact hix
  step as ⟨f, hf⟩
  try simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hF : FieldIs t n kept f fs[i.val] := by subst hf; exact h.fields.get hix hi
  step with field_private_in_spec h.gok h.group h.small h.ok hF x.place hpl (h.vecs_two (hf ▸ List.getElem_mem _)).2 as ⟨v, hv⟩
  have hv' : Shaped v.deref.val (privateForms t j fs[i.val]) := by
    rw [privateForms, ← hje]; simpa [alloc.vec.Vec.deref] using hv.1
  have hsz : sizeOf' (privateForms t j fs[i.val]) = formsSize (privateForms t j fs[i.val]) := rfl
  step with Shaped.len_spec hv' (by rw [hsz]; omega) as ⟨m, hm⟩
  rw [hsz] at hm
  have hstl : st.val ≤ pr.len.val := by rw [Slice.len_val]; show st.val ≤ pr.val.length; omega
  step as ⟨d, hd⟩
  rw [if_pos (by scalar_tac)]
  have hroom : st.val + m.val ≤ Usize.max := by omega
  step as ⟨e3, he3⟩
  step as ⟨s, hs⟩
  rw [hs, ← hpr', bytesOf, fieldForms_eq _ _ _ hi, ← hst, ← hm]
  simp [List.slice, bytes, List.map_take, List.map_drop, he3]
@[step] theorem landed_private_spec (h : LandedIs x t n kept fs common private') {j : Party G}
    (hj : (allParties t)[x.place.val]? = some j) (hp : PrivateFits t j fs private') (i : Usize) (hi : i.val < fs.length) :
    x.private i ⦃ s => bytes s.val = bytesOf (privateForms t j) fs i.val private' ⦄ := landed_private_at h.toLandedAt hj hp i hi
end Refine.MoulinMajorityFull
