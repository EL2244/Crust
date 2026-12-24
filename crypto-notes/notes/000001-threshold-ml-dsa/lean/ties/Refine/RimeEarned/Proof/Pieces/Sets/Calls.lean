import Refine.RimeEarned.Proof.Pieces.Sets.Lists
/-! # The calls of sets.rs -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem has_spec {s S} (h : Names s S) (i : U16) : pieces.sets.has s i ⦃ b => b = true ↔ i.val ∈ S ⦄ := by
  have p := h.pos i.val
  unfold pieces.sets.has
  split_ifs with c1 c2
  · have c1 : i.val ≠ 0 := by simpa [UScalar.eq_equiv] using c1
    have c2 : i.val ≤ 64 := c2
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and]
    rw [h, hy, ← hj, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
    exact (iff_of_eq (congrArg (· = 1) (Nat.and_one_is_mod _))).trans (and_iff_right (by omega)).symm
  · have c2 : ¬ i.val ≤ 64 := c2
    simpa using fun m => c2 (p m).2
  · have c1 : i.val = 0 := by simpa [UScalar.eq_equiv] using c1
    simpa using fun m => by have := (p m).1; omega
theorem one_spec (i : U16) (h : 1 ≤ i.val ∧ i.val ≤ 64) : pieces.sets.one i ⦃ (IsSet · [i.val]) ⦄ := by
  unfold pieces.sets.one
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  refine .of_val ?_ (by simp) (by simpa using h.1)
  have : 2 ^ (i.val - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [hy, hj, Nat.shiftLeft_eq, U64.size, U64.numBits]
  simp only [UScalarTy.U64_numBits_eq, bitset, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [one_mul]; exact Nat.mod_eq_of_lt this
omit [rime_earned.Ext] in
theorem AreSets.at {v : List U64} {L : List Parties} (h : AreSets v L) {m : ℕ} (hm : m < L.length) : IsSet v[m]! L[m]! := by
  have l := h.length_eq
  rw [getElem!_pos v m (by omega), getElem!_pos L m hm]
  exact h.get (by omega) hm
theorem holding_spec (v : Slice U64) {L s G} (hv : AreSets v.val L) (hs : Names s G) :
    pieces.sets.holding v s ⦃ r => nats r.val = holding L G ⦄ := by
  have l := hv.length_eq
  unfold pieces.sets.holding pieces.sets.holding_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter (G ⊆ L[·]!)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < v.val.length := by simpa using hi
    have b : r.val.length ≤ i.val := by
      rw [← nats_length, hr]; exact (List.length_filter_le _ _).trans (by simp)
    have := v.property
    unfold pieces.sets.holding_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index v i hi) fun u hu => ?_
    have q := (hv.at (m := i.val) (by omega)).1.subset hs
    rw [List.range_succ, List.filter_append, ← hr, hu]
    split_ifs with c
    · step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using q.1 c)]; simp [hw, nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using mt q.2 c)]; simp⟩
  · intro it it' r e hr
    unfold pieces.sets.holding_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, holding, ← l]; simp⟩
theorem size_spec {s S} (h : IsSet s S) : family.size s ⦃ n => n.val = S.length ⦄ := by
  unfold family.size
  step as ⟨i, hi⟩
  rw [h.unique (isSet_members s), members_length, ← hi]
  simp
theorem least_spec {s S} (h : IsSet s S) (hne : S ≠ []) : family.least s ⦃ i => i.val = S.headD 0 ⦄ := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have b := h.le.2 a List.mem_cons_self
  have e : (List.range 64).findIdx s.val.testBit = a - 1 := by
    rw [List.findIdx_eq (by simp; omega)]
    refine ⟨by simpa using ((h.1 a).1 List.mem_cons_self).2, fun j hj => ?_⟩
    simp only [List.getElem_range, ← Bool.not_eq_true, h.1.bit]
    intro m
    rcases List.mem_cons.1 m with q | q
    · omega
    · have := (List.pairwise_cons.1 h.2).1 _ q; omega
  unfold family.least
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .U16 i).val = a - 1 := by
    rw [UScalar.cast_val_eq, hi, e]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  step as ⟨j, hj⟩
  simp only [List.headD_cons]; omega
theorem choose_spec (n k : Usize) (hn : n.val ≤ 19) : family.choose n k ⦃ r => r.val = n.val.choose k.val ⦄ := by
  have big := @usize_big
  unfold family.choose
  split_ifs with c
  · have c : n.val < k.val := c
    exact (spec_ok _).2 (by rw [Nat.choose_eq_zero_of_lt c]; rfl)
  have c : ¬ n.val < k.val := c
  unfold family.choose_loop
  refine index_loop _ (fun a (r : Usize) => r.val = n.val.choose a) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro a it it' r ha e hr
    have b : r.val ≤ 2 ^ 19 := hr ▸ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hn)
    simp only [family.choose_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have : r.val * i.val ≤ 2 ^ 19 * 19 := Nat.mul_le_mul b (by omega)
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    refine ⟨_, rfl, ?_⟩
    rw [h3, h1, h2, hi, hr, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · intro it it' r e hr
    simp only [family.choose_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
/-- The place of an entry of a rising list. -/
theorem place_in_spec (v : Slice Usize) (y : Usize) {L : List ℕ} (hv : nats v.val = L) (up : L.Pairwise (· < ·)) (hy : y.val ∈ L)
    (hl : L.length ≤ 2 ^ 20) : family.place_in v y ⦃ r => r.val = L.idxOf y.val ⦄ := by
  have big := @usize_big
  have lv : v.val.length = L.length := by rw [← hv, nats_length]
  have lt := List.idxOf_lt_length_of_mem hy
  have at' := List.getElem_idxOf lt
  generalize L.idxOf y.val = n at *
  unfold family.place_in family.place_in_loop
  refine loop.spec_decr_nat (fun x : Usize × Usize => x.2.val - x.1.val) (fun x => x.1.val ≤ n ∧ n < x.2.val ∧ x.2.val ≤ L.length) _ _ _ ?_
    ⟨by simp, by simp [lv, lt], by simp [lv]⟩
  rintro ⟨lo, hi⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold family.place_in_loop.body
  step as ⟨i, hi'⟩
  split_ifs with c
  · have c : 1 < i.val := c
    step as ⟨i1, e1⟩
    step as ⟨mid, e2⟩
    refine spec_bind (slice_index v mid (by omega)) fun u hu => ?_
    have m : mid.val < L.length := by omega
    have eu : u.val = L[mid.val] := by rw [hu, ← Picks.size_get, hv, getElem!_pos]
    split_ifs with d
    · have d : u.val ≤ y.val := d
      refine (spec_ok _).2 ⟨?_, h2, h3, by dsimp only; omega⟩
      by_contra q
      have := List.pairwise_iff_getElem.1 up n mid.val lt m (by dsimp only at q; omega)
      omega
    · have d : ¬ u.val ≤ y.val := d
      refine (spec_ok _).2 ⟨h1, ?_, by dsimp only; omega, by dsimp only; omega⟩
      by_contra q
      rcases Nat.eq_or_lt_of_le (show mid.val ≤ n by dsimp only at q; omega) with z | z
      · subst z; omega
      · have := List.pairwise_iff_getElem.1 up mid.val n m lt z; omega
  · have c : ¬ 1 < i.val := c
    exact (spec_ok _).2 (by omega)
end Refine.RimeEarned.Pieces
