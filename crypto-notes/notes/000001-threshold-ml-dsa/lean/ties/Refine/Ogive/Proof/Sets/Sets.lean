import Refine.Ogive.Proof.Sets.Math
/-! # Sets of parties in the code -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
variable [X : ogive.Ext]

@[step] theorem only_spec (i : U16) (h : 1 ≤ i.val ∧ i.val ≤ 16) : sets.only i ⦃ r => r.val = single i.val ⦄ := by
  unfold sets.only
  step as ⟨j, hj⟩
  step as ⟨r, hr⟩
  have := single_lt h.2
  rw [hr, hj, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (by simpa [U16.size, U16.numBits, single] using this)
@[step] theorem has_spec (s i : U16) : sets.has s i ⦃ b => (b = true ↔ has s.val i.val) ⦄ := by
  unfold sets.has has
  split
  · rename_i k0
    have k0 : 1 ≤ i.val := by scalar_tac
    split
    · rename_i k1
      have k1 : i.val ≤ 16 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, k0, k1, true_and]
      rw [UScalar.eq_equiv, UScalar.val_and, ha, hj, Nat.testBit, show (1#u16).val = 1 from rfl, Nat.and_comm]
      rcases Nat.mod_two_eq_zero_or_one (s.val >>> (i.val - 1)) with c | c <;> simp [c]
    · rename_i k1
      have : ¬ i.val ≤ 16 := by scalar_tac
      simp [this]
  · rename_i k0
    have : ¬ 1 ≤ i.val := by scalar_tac
    simp [this]
@[step] theorem members_spec (s : U16) : sets.members s ⦃ r => nats r.val = members s.val ⦄ := by
  unfold sets.members sets.members_loop
  refine span_loop steps16 _ (fun k v => nats v.val = (List.range' 1 (k - 1)).filter (has s.val ·)) _ _ _ _ rfl ?_ ?_
  · intro i it it' v h1 h2 e hv
    have h1 : 1 ≤ i.val := h1
    have h2 : i.val < 17 := h2
    have l : v.val.length ≤ 16 := by
      rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp; omega)
    have := usize_big
    have r : List.range' 1 (i.val + 1 - 1) = List.range' 1 (i.val - 1) ++ [i.val] := by
      rw [show i.val + 1 - 1 = (i.val - 1) + 1 by omega, List.range'_1_concat]; congr 2; omega
    simp only [sets.members_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    split
    · rename_i c
      step as ⟨w, hw⟩
      exact .inl ⟨_, rfl, by rw [hw, r, List.filter_append, nats_append, hv]; simp [nats, hb.1 c]⟩
    · rename_i c
      exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [r, List.filter_append, hv]; simp [show ¬ has s.val i.val from fun k => c (hb.2 k)]⟩)
  · intro it it' v e hv
    simp only [sets.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
@[step] theorem all_spec' (n : U16) (h : n.val ≤ 16) : sets.all n ⦃ r => r.val = 2 ^ n.val - 1 ⦄ := by
  unfold sets.all
  have p : 2 ^ n.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h
  have p0 := Nat.two_pow_pos n.val
  step as ⟨a, ha⟩
  have ea : a.val = 2 ^ n.val := by
    rw [ha, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  step as ⟨b, hb⟩
  rw [UScalar.cast_val_eq, hb, ea]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
@[step] theorem size_spec (s : U16) : sets.size s ⦃ r => r.val = size s.val ⦄ := by
  unfold sets.size sets.place sets.place_loop
  refine span_loop steps16 _ (fun k v => v.val = ((List.range' 1 (k - 1)).filter (has s.val ·)).length) _ _ _ _ rfl ?_ ?_
  · intro i it it' v h1 h2 e hv
    have h1 : 1 ≤ i.val := h1
    have h2 : i.val < 17 := h2
    have l : v.val ≤ 16 := by rw [hv]; exact (List.length_filter_le ..).trans (by simp; omega)
    have := usize_big
    have r : List.range' 1 (i.val + 1 - 1) = List.range' 1 (i.val - 1) ++ [i.val] := by
      rw [show i.val + 1 - 1 = (i.val - 1) + 1 by omega, List.range'_1_concat]; congr 2; omega
    simp only [sets.place_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    split
    · rename_i c
      step as ⟨w, hw⟩
      exact .inl ⟨_, rfl, by rw [hw, r, List.filter_append, hv]; simp [hb.1 c]⟩
    · rename_i c
      exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [r, List.filter_append, hv]; simp [show ¬ has s.val i.val from fun k => c (hb.2 k)]⟩)
  · intro it it' v e hv
    simp only [sets.place_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
@[step] theorem dealer_spec (c : U16) : sets.dealer c ⦃ r => r.val = dealer c.val ⦄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dealer_le c.val
  unfold sets.dealer sets.dealer_loop
  refine loop.spec_decr_nat (fun i => 17 - i.val) (fun i => 1 ≤ i.val ∧ i.val ≤ dealer c.val) _ _ _ ?_ ⟨le_rfl, d1⟩
  rintro i ⟨h1, h2⟩
  unfold sets.dealer_loop.body
  step as ⟨b, hb⟩
  split
  · rename_i k
    have k := hb.1 k
    have : i.val ≠ dealer c.val := fun e => d3 (e ▸ k)
    step as ⟨j, hj⟩
    omega
  · rename_i k
    refine (spec_ok _).2 ?_
    by_contra ne
    exact k (hb.2 (d4 _ h1 (by simp only at ne; omega)))
omit X in
theorem slice_eq' {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rw [e, hx, getElem!_pos]
omit X in
/-- A loop that keeps the words of a slice with a property. -/
theorem sift_loop (l : Slice U16) (p : ℕ → Bool)
    (body : Span × alloc.vec.Vec U16 → Result (ControlFlow (Span × alloc.vec.Vec U16) (alloc.vec.Vec U16)))
    (hs : ∀ (a : Usize) it it' (v : alloc.vec.Vec U16), a.val < l.val.length → nextOf it = ok (some a, it') → v.val.length < Usize.max →
      body (it, v) ⦃ r => ∃ w, r = cont (it', w) ∧ w.val = if p (l.val[a.val]!).val then v.val ++ [l.val[a.val]!] else v.val ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, l.len⟩, alloc.vec.Vec.new U16) ⦃ r => nats r.val = (nats l.val).filter p ⦄ := by
  refine index_loop body (fun k v => nats v.val = ((nats l.val).take k).filter p) _ _ _ _ (by simp) rfl ?_ ?_
  · intro a it it' v ha e hv
    have ha : a.val < l.val.length := by simpa using ha
    have : v.val.length ≤ a.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    have := l.property
    refine spec_mono (hs a it it' v ha e (by omega)) ?_
    rintro _ ⟨w, rfl, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using ha), List.filter_append, ← hv, hw,
      show (nats l.val)[a.val]'(by simpa using ha) = (l.val[a.val]!).val by simp [nats, ha]]
    generalize l.val[a.val]! = u
    cases c : p u.val <;> simp [c, nats]
  · intro it it' v e hv
    refine spec_mono (hd it it' v e) fun _ h => ⟨_, h, ?_⟩
    rw [hv, List.take_of_length_le (by simp)]
@[step] theorem dealt_spec (blocks : Slice U16) (i : U16) :
    sets.dealt blocks i ⦃ r => nats r.val = (nats blocks.val).filter (dealer · = i.val) ⦄ := by
  unfold sets.dealt sets.dealt_loop
  refine sift_loop blocks (fun U => decide (dealer U = i.val)) _ ?_ ?_
  · intro a it it' v ha e l
    simp only [sets.dealt_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_eq' blocks a ha]
    generalize blocks.val[a.val]! = u
    step as ⟨d, hd⟩
    split
    · rename_i c
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, if_pos (by rw [← hd, c]; simp)]⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by rw [← hd]; simpa [UScalar.eq_equiv] using c)]⟩
  · intro it it' v e
    simp [sets.dealt_loop.body, e]
@[step] theorem without_spec (l : Slice U16) (j : U16) : sets.without l j ⦃ r => nats r.val = (nats l.val).filter (¬ has · j.val) ⦄ := by
  unfold sets.without sets.without_loop
  refine sift_loop l (fun U => decide (¬ has U j.val)) _ ?_ ?_
  · intro a it it' v ha e hl
    simp only [sets.without_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_eq' l a ha]
    generalize l.val[a.val]! = u
    step as ⟨b, hb⟩
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simpa using hb.1 c)]⟩
    · rename_i c
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, if_pos (by simpa using fun k => c (hb.2 k))]⟩
  · intro it it' v e
    simp [sets.without_loop.body, e]
@[step] theorem index_spec (l : Slice U16) (c : U16) : sets.index l c ⦃ r => r.val = (nats l.val).idxOf c.val ⦄ := by
  unfold sets.index sets.index_loop
  refine loop.spec_decr_nat (fun a => l.val.length - a.val)
    (fun a => a.val ≤ l.val.length ∧ c.val ∉ (nats l.val).take a.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro a ⟨h1, h2⟩
  have stop (k : (nats l.val).idxOf c.val ≤ a.val) : a.val = (nats l.val).idxOf c.val := by
    by_contra ne
    have lt : (nats l.val).idxOf c.val < a.val := by omega
    exact h2 (List.mem_take_iff_getElem.2 ⟨_, by simp; omega, List.getElem_idxOf (by simp; omega)⟩)
  unfold sets.index_loop.body
  simp only
  split
  · rename_i k
    have k : a.val < l.val.length := by scalar_tac
    have g : (nats l.val)[a.val]'(by simpa using k) = (l.val[a.val]!).val := by simp [nats, k]
    rw [slice_eq' l a k, bind_tc_ok]
    split
    · rename_i ne
      step as ⟨b, hb⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb, List.take_succ_eq_append_getElem (by simpa using k), List.mem_append, g]
      simp only [h2, false_or, List.mem_singleton]
      intro e; revert ne; simp [UScalar.eq_equiv, e]
    · rename_i ne
      refine (spec_ok _).2 (stop ?_)
      have : (l.val[a.val]!).val = c.val := by revert ne; simp [UScalar.eq_equiv]
      by_contra lt
      exact List.not_of_lt_findIdx (p := (· == c.val)) (Nat.lt_of_not_le lt) |> fun z => by rw [g, this] at z; simp at z
  · rename_i k
    exact (spec_ok _).2 (stop (by have := List.idxOf_le_length (l := nats l.val) (a := c.val); simp at this; scalar_tac))
@[step] theorem sets_spec (n : U16) (count : Usize) (h : n.val ≤ 16) :
    sets.sets n count ⦃ r => nats r.val = (List.range (2 ^ n.val)).filter (size · = count.val) ⦄ := by
  unfold sets.sets sets.sets_loop
  have p : 2 ^ n.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h
  step as ⟨a, ha⟩
  have ea : a.val = 2 ^ n.val := by
    rw [ha, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  refine span_loop steps32 _ (fun k v => nats v.val = (List.range k).filter (size · = count.val)) _ _ _ _ rfl ?_ ?_
  · intro i it it' v _ h2 e hv
    have l : v.val.length ≤ i.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    have := usize_big
    have ec : (UScalar.cast .U16 i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    simp only [sets.sets_loop.body, e, bind_tc_ok, lift]
    step as ⟨b, hb⟩
    rw [ec] at hb
    split
    · rename_i c
      step as ⟨w, hw⟩
      exact .inl ⟨_, rfl, by rw [hw, List.range_succ, List.filter_append, nats_append, hv]; simp [nats, ← hb, c, ec]⟩
    · rename_i c
      exact (spec_ok _).2 (.inl ⟨_, rfl, by
        rw [List.range_succ, List.filter_append, hv]; simpa [← hb, UScalar.eq_equiv] using c⟩)
  · intro it it' v e hv
    simp only [sets.sets_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, ← ea]; simp⟩
@[step] theorem singles_spec (n : U16) (h : n.val ≤ 16) : describe.singles n ⦃ r => nats r.val = (List.range' 1 n.val).map single ⦄ := by
  unfold describe.singles describe.singles_loop
  step as ⟨m, hm⟩
  refine span_loop steps16 _ (fun k v => nats v.val = (List.range' 1 (k - 1)).map single) _ _ _ _ rfl ?_ ?_
  · intro i it it' v h1 h2 e hv
    have h1 : 1 ≤ i.val := h1
    have l : v.val.length ≤ 16 := by rw [← nats_length, hv]; simp; omega
    have := usize_big
    have r : List.range' 1 (i.val + 1 - 1) = List.range' 1 (i.val - 1) ++ [i.val] := by
      rw [show i.val + 1 - 1 = (i.val - 1) + 1 by omega, List.range'_1_concat]; congr 2; omega
    simp only [describe.singles_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨w, hw⟩
    exact .inl ⟨_, rfl, by rw [hw, r, List.map_append, nats_append, hv]; simp [nats, hb]⟩
  · intro it it' v e hv
    simp only [describe.singles_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, hm]; simp⟩

/-! ## Words as sets -/
theorem and_val (s t : U16) : (s &&& t).val = s.val &&& t.val := by
  exact UScalar.val_and s t
theorem or_val (s t : U16) : (s ||| t).val = s.val ||| t.val := by
  exact UScalar.val_or s t
/-- The members of s outside t. -/
theorem has_and_not (s t : U16) (i : ℕ) : has (s &&& ~~~t).val i ↔ has s.val i ∧ ¬ has t.val i := by
  by_cases k : 1 ≤ i ∧ i ≤ 16
  · have : (~~~t).val.testBit (i - 1) = !t.val.testBit (i - 1) := by
      show (~~~t.bv).getLsbD (i - 1) = !t.bv.getLsbD (i - 1)
      rw [BitVec.getLsbD_not]; simp; omega
    simp [has, Nat.testBit_and, this, k.1, k.2]
  · simp only [has]; tauto
theorem and_not_zero (s t : U16) : (s &&& ~~~t) = 0#u16 ↔ ∀ i, has s.val i → has t.val i := by
  rw [UScalar.eq_equiv, show (0#u16).val = 0 from rfl, zero_iff _ (s &&& ~~~t).hBounds]
  simp only [has_and_not]; exact forall_congr' fun i => by tauto
theorem and_not_zero' (s t : U16) : (s &&& ~~~t) = 0#u16 ↔ s.val &&& t.val = s.val := by
  rw [and_not_zero]
  refine ⟨fun h => Nat.eq_of_testBit_eq fun e => ?_, fun h i k => ⟨k.1, k.2.1, ?_⟩⟩
  · rw [Nat.testBit_and]
    cases c : s.val.testBit e
    · simp
    · have lt : e < 16 := by
        by_contra g
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le s.hBounds (Nat.pow_le_pow_right (by decide) (by simpa [UScalarTy.numBits] using g)))] at c
        cases c
      simpa using (h (e + 1) ⟨by omega, by omega, by simpa using c⟩).2.2
  · have := k.2.2
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.2
theorem members_and (s t : U16) : members (s &&& t).val = (members s.val).filter (has t.val ·) := by
  rw [and_val, members_inter]
theorem members_and_not (s t : U16) : members (s &&& ~~~t).val = (members s.val).filter (¬ has t.val ·) := by
  simp only [members, List.filter_filter]
  exact List.filter_congr fun i _ => by simp only [has_and_not]; by_cases has s.val i <;> by_cases has t.val i <;> simp [*]

/-! ## Terms -/
variable {x : describe.Terms} {τ : Terms}
theorem seeded_eq (h : IsTerms x τ) : describe.Terms.seeded x = ok (decide (τ.form = .three)) := by
  rw [describe.Terms.seeded, form_eq, h.form]; rfl
@[step] theorem seeded_spec (h : IsTerms x τ) : describe.Terms.seeded x ⦃ b => (b = true ↔ τ.form = .three) ⦄ := by
  rw [seeded_eq h]; simp
@[step] theorem width_spec (h : IsTerms x τ) : describe.Terms.places x ⦃ r => r.val = τ.width ⦄ := by
  unfold describe.Terms.places Terms.width
  rw [form_eq, h.form, bind_tc_ok, form_three]
  by_cases c : τ.form = .three <;> simp [c]
@[step] theorem serves_spec (h : IsTerms x τ) (s : U16) : describe.Terms.serves x s ⦃ b => (b = true ↔ τ.Serves s.val) ⦄ := by
  have hN := h.fit.N
  have eN := h.N
  unfold describe.Terms.serves Terms.Serves
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  have w : (s &&& ~~~a) = 0#u16 ↔ Within s.val τ.N := by
    rw [and_not_zero', ha, eN, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_iff_lt (Nat.two_pow_pos _).ne']; rfl
  refine spec_bind (Pₘ := fun b => b = true ↔ Within s.val τ.N ∧ size s.val = τ.width) ?_ fun b hb => ?_
  · split
    · rename_i c
      step as ⟨i, hi⟩
      refine spec_bind (width_spec h) fun j hj => (spec_ok _).2 ?_
      simp [UScalar.eq_equiv, hi, hj, w.1 c]
    · rename_i c
      simp [show ¬ Within s.val τ.N from fun k => c (w.2 k)]
  split
  · rename_i c
    have c := hb.1 c
    rw [form_eq, h.form, bind_tc_ok, form_three]
    by_cases f : τ.form = .three
    · simp [f, c]
    · simp only [f, decide_false, Bool.false_eq_true, if_false]
      step as ⟨i, hi⟩
      simp [UScalar.eq_equiv, hi, c, h.team]
  · rename_i c
    have : ¬ (Within s.val τ.N ∧ size s.val = τ.width) := fun k => c (hb.2 k)
    simp only [spec_ok, Bool.false_eq_true, false_iff]; tauto
end Refine.Ogive
