import Refine.MoulinHelped.Core.Proof.Shamir.SpecBase
import Refine.MoulinHelped.Core.Proof.Shamir.SpecSmall
/-! # Fit::new and Fit::at_zero -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

namespace PointsFit
abbrev next := core.iter.range.IteratorRange.next core.iter.range.StepUsize
omit [Fact m.Prime] X in
theorem range_loop {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (J : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : J it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → next it = ok (some i, it') →
      J i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ J (i.val + 1) s' ⦄)
    (hd : ∀ it s, next it = ok (none, it) → J n s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ J x.1.start.val x.2)
    _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by rw [← h1, ← e2], by dsimp only; rw [e1]; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, h5, h6⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    subst h5
    have e' : next it = ok (none, it) := by rw [h6] at e; exact e
    have : it.start.val = n := by omega
    refine spec_mono (hd _ s e' (this ▸ h3)) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
end PointsFit

theorem points_Fit_new_spec (L : Laws I m) (parties : Slice U8) (degree : Usize) (ws : alloc.vec.Vec (alloc.vec.Vec F))
    (h : degree.val + 1 ≤ parties.val.length) (hw : ∀ w ∈ ws.val, Goods L w.val)
    (hl : ws.val.length + (parties.val.length - (degree.val + 1)) ≤ Usize.max) :
    shamir.Fit.new I parties degree ws ⦃ F' =>
      FitIs L F' (FitL.new (parties.val.map (·.val)) degree.val (ws.val.map fun w => w.val.map L.val)) ⦄ := by
  unfold shamir.Fit.new
  step with points_numbers_spec L parties as ⟨ps, hpg, hpv⟩
  have hpl : ps.val.length = parties.val.length := by
    have := congr_arg List.length hpv; simpa [numL] using this
  step as ⟨i, hi⟩
  step as ⟨base, hb⟩
  step as ⟨i1, hi1⟩
  have hbv : base.val.map L.val = (numL (parties.val.map (fun x => x.val))).take (degree.val + 1) := by
    rw [hb, ← hpv, hi]; simp [List.slice]
  have hbg : Goods L base.val := fun x hx => hpg x (by rw [hb] at hx; simp [List.slice] at hx; exact List.mem_of_mem_take hx)
  unfold shamir.Fit.new_loop
  let J : ℕ → alloc.vec.Vec (alloc.vec.Vec F) → Prop := fun k w => degree.val + 1 ≤ k ∧
    w.val.length = ws.val.length + (k - (degree.val + 1)) ∧ (∀ v ∈ w.val, Goods L v.val) ∧
    w.val.map (fun v => v.val.map L.val) = ws.val.map (fun v => v.val.map L.val) ++
      (((numL (parties.val.map (fun x => x.val)) : List (ZMod m)).drop (degree.val + 1)).take (k - (degree.val + 1))).map
        (fun p => lagrL ((numL (parties.val.map (fun x => x.val))).take (degree.val + 1)) p)
  refine spec_bind (PointsFit.range_loop _ ps.val.length J (J ps.val.length) _ ws (by simp) (by simp [hi1, hpl]; omega)
    ⟨by simp [hi1], by simp [hi1], hw, by simp [hi1]⟩ ?_ ?_) ?_
  · intro k it it' w hk e hJ
    obtain ⟨j0, j1, j2, j3⟩ := hJ
    simp only [shamir.Fit.new_loop.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    step as ⟨t, ht⟩
    have htg : L.good t := hpg t (by rw [ht]; exact List.getElem_mem _)
    step with points_lagrange_spec L base hbg t htg as ⟨v, hvg, hvv⟩
    step as ⟨w', hw'⟩
    refine ⟨_, rfl, by omega, by simp [hw', j1]; omega, ?_, ?_⟩
    · intro v' hv'
      rw [hw'] at hv'
      simp only [List.mem_append, List.mem_singleton] at hv'
      rcases hv' with hv' | hv'
      · exact j2 _ hv'
      · exact hv' ▸ hvg
    · have hk' : k.val + 1 - (degree.val + 1) = (k.val - (degree.val + 1)) + 1 := by omega
      have hidx : (List.drop (degree.val + 1) (numL (parties.val.map (fun x => x.val)) : List (ZMod m)))[k.val - (degree.val + 1)]? = some (L.val t) := by
        rw [List.getElem?_drop, show degree.val + 1 + (k.val - (degree.val + 1)) = k.val by omega, ← hpv, List.getElem?_map,
          List.getElem?_eq_getElem hk, ht]
        rfl
      have ht1 : List.take (k.val - (degree.val + 1) + 1) (List.drop (degree.val + 1) (numL (parties.val.map (fun x => x.val)) : List (ZMod m))) =
          List.take (k.val - (degree.val + 1)) (List.drop (degree.val + 1) (numL (parties.val.map (fun x => x.val)))) ++ [L.val t] := by
        rw [List.take_add_one, hidx]; rfl
      rw [hw', List.map_append, j3, hk', ht1, List.map_append, List.append_assoc]
      simp [hvv, hbv]
  · intro it s e hJ
    simp only [shamir.Fit.new_loop.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hJ⟩
  · intro x hJ
    obtain ⟨j0, j1, j2, j3⟩ := hJ
    refine (spec_ok _).2 ?_
    unfold FitIs FitL.new
    have hd : (List.drop (degree.val + 1) (numL (parties.val.map (fun x => x.val)) : List (ZMod m))).length ≤ ps.val.length - (degree.val + 1) := by
      simp [numL, hpl]
    refine ⟨by simp, by simp, ?_, j2, ?_, ?_⟩
    · rw [j3, List.take_of_length_le hd]
    · simp
    · simp [numL]; omega

/-- at_zero opens the value at 0. -/
@[step] theorem points_Fit_at_zero_spec (L : Laws I m) (parties : Slice U8) (degree : Usize)
    (h : degree.val + 1 ≤ parties.val.length) :
    shamir.Fit.at_zero I parties degree ⦃ F' => FitIs L F' (FitL.atZero (parties.val.map (·.val)) degree.val) ⦄ := by
  unfold shamir.Fit.at_zero
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  step with points_numbers_spec L s as ⟨v, hvg, hvv⟩
  refine spec_bind L.zero ?_
  rintro z ⟨hzg, hzv⟩
  step with points_lagrange_spec L (alloc.vec.Vec.deref v) (by simpa [alloc.vec.Vec.deref] using hvg) z hzg as ⟨v1, hv1g, hv1v⟩
  have hwc : (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) 1#usize).val = [] := rfl
  step as ⟨ws1, hws1⟩
  rw [hwc] at hws1
  have hsl := parties.property
  refine spec_mono (points_Fit_new_spec L parties degree ws1 h ?_ ?_) ?_
  · intro w hw
    rw [hws1] at hw
    simp at hw
    subst hw; exact hv1g
  · rw [hws1]; simp; omega
  · intro F' hF'
    convert hF' using 2
    unfold FitL.atZero
    congr 1
    rw [hws1]
    simp [hv1v, hvv, hzv, hs, List.slice, alloc.vec.Vec.deref, hi]

end Refine.Helped
