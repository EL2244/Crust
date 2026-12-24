import Refine.MoulinMajorityFull.Proof.PackedSumsTurnNew
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem tell_others_spec (seats : alloc.vec.Vec U8) (dealer : U8) (R : Usize) (hR : R.val = seats.val.length) :
    packed.sums.Layout.tell_loop0 { start := 0#usize, «end» := R } seats dealer (alloc.vec.Vec.with_capacity U8 R) ⦃ o =>
      o.val = seats.val.filter (fun x => decide (x ≠ dealer)) ⦄ := by
  unfold packed.sums.Layout.tell_loop0
  refine span_loop _ (fun p (o : alloc.vec.Vec U8) => o.val = (seats.val.take p).filter (fun x => decide (x ≠ dealer)))
    _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' o hk en I0
    simp only [packed.sums.Layout.tell_loop0.body, en, bind_tc_ok]
    have hk' : k.val < seats.val.length := by omega
    step as ⟨x, hx⟩
    split
    · rename_i e
      have hne : x ≠ dealer := by intro h; simp [h] at e
      step as ⟨x2, hx2⟩
      step as ⟨o', ho'⟩
      · have := congrArg List.length I0
        have := List.length_filter_le (fun x => decide (x ≠ dealer)) (seats.val.take k.val)
        simp at *; scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [ho', I0, List.take_add_one, List.getElem?_eq_getElem hk', List.filter_append, hx2, ← hx]
      simp only [Option.toList_some, List.filter_cons, List.filter_nil]
      rw [if_pos (decide_eq_true hne)]
    · rename_i e
      have heq : x = dealer := by by_contra h; exact e (by simp [h])
      refine ⟨_, rfl, ?_⟩
      rw [I0, List.take_add_one, List.getElem?_eq_getElem hk', List.filter_append, ← hx]
      simp [heq]
  · intro it it' o en I0
    simp only [packed.sums.Layout.tell_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I0, List.take_of_length_le (by omega)]

theorem tell_turns_spec (L : Laws I m) (seats others : alloc.vec.Vec U8) (hsn : seats.val.Nodup) (hon : others.val.Nodup)
    (degree : Usize) (dealer : U8) («at» : Slice F) (ha : ∀ x ∈ «at».val, L.good x) (own : F) (hown : L.good own)
    (first : Usize) (hdeg : degree.val + 1 ≤ Usize.max) (hf : first.val + seats.val.length ≤ Usize.max) (C : Usize) :
    packed.sums.Layout.tell_loop1 I { start := 0#usize, «end» := first } seats degree dealer «at» others own
      (alloc.vec.Vec.with_capacity (packed.sums.Turn F) C) ⦃ ts =>
      ts.val.length = first.val ∧ ∀ q (hq : q < ts.val.length),
        TurnIs L seats.val others.val (toldB seats.val degree.val q dealer) (L.val own) «at».val (ts.val[q]) ⦄ := by
  unfold packed.sums.Layout.tell_loop1
  refine span_loop _ (fun p (ts : alloc.vec.Vec (packed.sums.Turn F)) => ts.val.length = p ∧ ∀ q (hq : q < ts.val.length),
      TurnIs L seats.val others.val (toldB seats.val degree.val q dealer) (L.val own) «at».val (ts.val[q]))
    _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro g0 it it' ts hg en ⟨j1, j2⟩
    simp only [packed.sums.Layout.tell_loop1.body, en, bind_tc_ok]
    step with turn_new_spec L (alloc.vec.Vec.deref seats) (alloc.vec.Vec.deref others) (by rw [Check.deref_val]; exact hsn)
      (by rw [Check.deref_val]; exact hon) degree dealer g0 own hown «at» ha hdeg (by rw [Check.deref_val]; omega) as ⟨tn, htn⟩
    have := pkUsizeBig
    step as ⟨ts', hts'⟩
    refine ⟨_, rfl, by rw [hts']; simp [j1], fun q hq => ?_⟩
    simp only [hts'] at hq ⊢
    by_cases hq' : q < ts.val.length
    · rw [List.getElem_append_left hq']; exact j2 q hq'
    · have : q = ts.val.length := by simp at hq; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [j1]; simpa [Check.deref_val] using htn
  · rintro it it' ts en ⟨j1, j2⟩
    simp only [packed.sums.Layout.tell_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, j1, j2⟩

theorem tell_next_spec (st : alloc.vec.Vec Usize) (R i base : Usize) (hl : (R.val + 1) * i.val + R.val < st.val.length)
    (hb : ∀ j ≤ R.val, base.val ≤ (st.val.map (·.val)).getD ((R.val + 1) * i.val + j) 0) :
    packed.sums.Layout.tell_loop2 { start := 0#usize, «end» := R } st R i base (alloc.vec.Vec.with_capacity Usize R) ⦃ nx =>
      nx.val.map (·.val) = (List.range R.val).map (fun j => (st.val.map (·.val)).getD ((R.val + 1) * i.val + j) 0 - base.val) ⦄ := by
  have hmx : st.val.length ≤ Usize.max := st.property
  unfold packed.sums.Layout.tell_loop2
  refine span_loop _ (fun p (nx : alloc.vec.Vec Usize) =>
    nx.val.map (·.val) = (List.range p).map (fun j => (st.val.map (·.val)).getD ((R.val + 1) * i.val + j) 0 - base.val))
    _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro j it it' nx hj en I0
    simp only [packed.sums.Layout.tell_loop2.body, en, bind_tc_ok]
    have hidx : (R.val + 1) * i.val + j.val < st.val.length := by omega
    have f1 : R.val + 1 ≤ Usize.max := by
      have : R.val + 1 ≤ (R.val + 1) * i.val + R.val + 1 := by nlinarith
      omega
    have f2 : (R.val + 1) * i.val + j.val ≤ Usize.max := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨x, hx⟩
    have hi3' : i3.val = (R.val + 1) * i.val + j.val := by rw [hi3, hi2, hi1]
    have hbx : base.val ≤ x.val := by
      have := hb j.val hj.le
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx] at this
      simp only [Option.map_some, Option.getD_some] at this
      rw [hx]; simp only [hi3']; exact this
    step as ⟨y, hy⟩
    step as ⟨nx', hnx'⟩
    · have := congrArg List.length I0; simp at this; scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [hnx', List.map_append, I0, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, hy, hx, hi3']
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl
  · intro it it' nx en I0
    simp only [packed.sums.Layout.tell_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩
end Refine.MoulinMajorityFull.Packed
