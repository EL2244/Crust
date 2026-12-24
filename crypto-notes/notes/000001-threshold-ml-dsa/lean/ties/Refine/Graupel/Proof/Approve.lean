import Refine.Graupel.Proof.Keys
import Refine.Graupel.Proof.Rising
/-! # Approvals -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

variable (C : Setting)
@[step] theorem formatted_spec (context message : Slice U8) (hm : message.length + 321 ≤ Usize.max) :
    session.formatted context message ⦃ out => if context.length ≤ 255 then
      ∃ v, out = .Ok v ∧ bytes v.val = formatted (bytes context.val) (bytes message.val) else out = .Err .Malformed ⦄ := by
  unfold session.formatted
  by_cases hc : context.length ≤ 255
  · simp only [hc, if_true]
    rw [if_neg (by scalar_tac)]
    step with prefixed_spec context message hc hm as ⟨v, hv⟩
    exact ⟨v, rfl, hv⟩
  · simp only [hc, if_false]
    rw [if_pos (by scalar_tac)]; simp
theorem key_file_form_spec (R : Bytes → Digest) (hR : Reports C.X R) (x : Slice U8) (hx : x.length ≤ 2 ^ 24) :
    @session.key_file_form C.X x ⦃ v => bytes v.val = 255 :: List.ofFn (R (bytes x.val)) ⦄ := by
  unfold session.key_file_form
  step as ⟨o1, e1⟩
  · simp [alloc.vec.Vec.with_capacity]; have := usize_big; omega
  rw [show @hash.report C.X x = C.X.hash_report x from rfl]
  step with hR x hx as ⟨d, hd⟩
  simp only [lift, bind_tc_ok]
  step as ⟨o2, e2⟩
  · rw [e1]; simp [alloc.vec.Vec.with_capacity]; have := usize_big; omega
  rw [e2, e1, ← hd, dig, ofFn_fixed 64 _ (by simp)]
  simp [alloc.vec.Vec.with_capacity]; rfl
theorem approves : C.Approves := by
  refine ⟨fun k s context message hm => ?_, fun R k s hR hg => ?_, fun a => by simp [party.Approval.impl.formatted],
    fun a => ?_, fun a k s => ?_⟩
  · unfold party.Approval.message
    step as ⟨v, hv⟩
    step with formatted_spec context message hm as ⟨r, hr⟩
    by_cases hc : context.length ≤ 255
    · simp only [hc, if_true] at hr ⊢
      obtain ⟨f, rfl, hf⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, hv, hf⟩
    · simp only [hc, if_false] at hr ⊢
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch, Coord.residual_err]
  · unfold party.Approval.key_file
    simp only [key.KeyShare.marked, bind_tc_ok]
    by_cases hk : k.mark = true
    · simp only [hk, if_true]
      simp only [key.KeyShare.impl.group, bind_tc_ok, key.GroupKey.id]
      step as ⟨e, he⟩
      rw [show @hash.key_id C.X e.deref = C.X.hash_key_id e.deref from rfl]
      step with hg.2.2.2 e.deref (by rw [deref_val, he]) as ⟨d, hd⟩
      step as ⟨v, hv⟩
      simp only [key.KeyShare.report]
      step with Keys.report_spec as ⟨r, hr⟩
      have hl : r.deref.length ≤ 2 ^ 24 := by
        rw [Slice.length, deref_val, ← bytes_length, hr]; simp [groupBytes]
      step with key_file_form_spec C R hR r.deref hl as ⟨f, hf⟩
      refine ⟨_, rfl, hd, hv, ?_⟩
      rw [hf, deref_val, hr]; rfl
    · simp [hk]
  · unfold party.Approval.is_key_file
    have e : (bytes a.formatted.val).head? = a.formatted.val.head?.map byte := by simp [bytes, List.head?_map]
    rw [e]
    step as ⟨b, hb⟩
    split
    · have : a.formatted.val = [] := by simp_all
      simp [this]
    · have hne : a.formatted.val ≠ [] := by simp_all
      obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil hne
      step as ⟨y, hy⟩
      have : y = x := by simp [hy, h]
      subst this
      simp only [h, List.head?_cons, Option.map_some, Option.some.injEq, decide_eq_true_eq]
      constructor
      · rintro rfl; rfl
      · intro hh; exact UScalar.eq_of_val_eq (by have := congrArg Fin.val hh; simpa using this)
  · unfold party.Approval.names
    simp only [full_index, bind_tc_ok, Rust.slice_eq, to_slice_val]
    by_cases h1 : a.key.val = k.val
    · simp only [h1, decide_true, if_true]
      have : a.key = k := Aeneas.Std.Array.ext _ _ h1
      simp [alloc.vec.Vec.index, this]
      rfl
    · simp only [h1, decide_false, Bool.false_eq_true, if_false, spec_ok, false_iff, not_and]
      exact fun e => absurd (by rw [e]) h1
end Refine.Graupel
