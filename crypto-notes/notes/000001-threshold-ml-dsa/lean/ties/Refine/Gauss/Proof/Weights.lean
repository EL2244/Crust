import Refine.Gauss.Proof.Base
import Refine.Gauss.Proof.Size
/-! # The weights of a variance -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

/-- Equality, kept from simp in the invariants of loops. -/
def Is {α : Type} (a b : α) : Prop := a = b
theorem steps64 : ByOne core.iter.range.StepU64 := core.iter.range.IteratorRange.next_U64_spec
theorem fold_step {σ : Type} (f : σ → ℕ → σ) (s : σ) {a i : ℕ} (h : a ≤ i) :
    (List.range' a (i + 1 - a)).foldl f s = f ((List.range' a (i - a)).foldl f s) i := by
  rw [show i + 1 - a = i - a + 1 by omega, List.range'_concat, List.foldl_append, show a + 1 * (i - a) = i by omega]; rfl
theorem cell_spec' (s : Slice ℤ) (i : Usize) (h : i.val < s.val.length) : s.index_usize i ⦃ x => x = s.val.getD i.val 0 ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, List.getD_eq_getElem]
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
theorem cast64 (x : Usize) : ((UScalar.cast .U64 x).val : ℤ) = x.val := by rw [usize_cast_u64]

theorem unit_eq : weights.unit = ok one := by
  simp only [weights.unit, ext.big, ext.shl, weights.F, bind_tc_ok]; exact congrArg ok (by decide +kernel)
theorem product_eq (a b : ℤ) : weights.product a b = ok (mulF a b) := by
  simp only [weights.product, ext.mul, ext.shr, weights.F, bind_tc_ok, mulF]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]; rfl
theorem pow4_spec (e : Usize) (h : e.val ≤ 1000) : weights.pow4 e ⦃ r => r = 4 ^ e.val ⦄ := by
  simp only [weights.pow4, ext.big, ext.shl, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [hi, pow_mul]; simp
theorem fdiv_signs (a b : ℤ) (hb : b ≠ 0) : a.fdiv b = a.tdiv b -
    if (a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0) then 1 else 0 := by
  have z : b ∣ a ↔ a.tmod b = 0 := Int.dvd_iff_tmod_eq_zero
  have p : 0 ≤ a → 0 ≤ a.tmod b := Int.tmod_nonneg b
  have n : a ≤ 0 → a.tmod b ≤ 0 := fun h => by
    have := Int.tmod_nonneg (a := -a) b (by omega)
    rw [Int.neg_tmod] at this; omega
  have s1 : 0 < b → b.sign = 1 := Int.sign_eq_one_of_pos
  have s2 : b < 0 → b.sign = -1 := Int.sign_eq_neg_one_of_neg
  rw [Int.fdiv_eq_tdiv]
  simp only [z]
  split_ifs <;> omega
theorem div_floor_spec (a b : ℤ) (hb : b ≠ 0) : weights.div_floor a b ⦃ r => r = a.fdiv b ⦄ := by
  simp only [weights.div_floor, ext.remainder, ext.quotient, ext.sign, ext.big, ext.sub, if_neg hb, bind_tc_ok, Std.lift]
  rw [fdiv_signs a b hb]
  generalize a.tmod b = r
  rcases lt_or_gt_of_ne hb with h | h
  · rw [if_pos h]
    step as ⟨i, hi⟩
    obtain rfl : i = 1#i8 := IScalar.eq_of_val_eq (by simpa using hi)
    congr 1
    split_ifs <;> first | omega | rfl
  · rw [if_neg (by omega)]
    step as ⟨i, hi⟩
    obtain rfl : i = (-1)#i8 := IScalar.eq_of_val_eq (by simpa using hi)
    congr 1
    split_ifs <;> first | omega | rfl

theorem moment_spec (m : Slice U8) (r : Usize) (hm : m.val.length ≤ 12) (hr : r.val ≤ 10) :
    weights.moment m r ⦃ x => x = Asum (nats m.val) r.val ⦄ := by
  simp only [weights.moment, ext.big, bind_tc_ok, weights.moment_loop]
  refine range_loop _ m.val.length (fun i (s : ℤ) => Is s (∑ l ∈ range i, (((nats m.val).getD l 0 : ℕ) : ℤ) * 4 ^ (r.val * l)))
    _ _ _ (by simp) (by simp) (by simp [Is]) ?_ ?_
  · rintro l it it' s hl e hs
    have : r.val * l.val ≤ 10 * 12 := Nat.mul_le_mul hr (by omega)
    simp only [weights.moment_loop.body, e, bind_tc_ok, ext.big, ext.mul, ext.add, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    refine spec_bind (pow4_spec i (by omega)) fun y hy => ?_
    rw [spec_ok]
    refine ⟨_, rfl, ?_⟩
    unfold Is at hs ⊢
    rw [sum_range_succ, hs, hy, hi, core.convert.num.FromU64U8.from_val_eq, hx,
      List.getD_eq_getElem _ _ (by simpa using hl)]
    simp [nats]
  · rintro it s e hs
    simp only [weights.moment_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [Asum, range_sum, nats_length]; exact hs⟩
theorem inverse_spec (num den : U64) (m : Slice U8) (hm : m.val.length ≤ 12)
    (h : (4 * num.val - den.val * Asum (nats m.val) 1 : ℤ) ≠ 0) :
    weights.inverse num den m ⦃ x => x = wInv num.val den.val (nats m.val) ⦄ := by
  simp only [weights.inverse, unit_eq, ext.big, ext.mul, ext.sub, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi : i.val = m.val.length + 1 := by simpa using hi
  refine spec_bind (pow4_spec i (by omega)) fun y hy => ?_
  refine spec_bind (moment_spec m 1#usize hm (by simp)) fun a ha => ?_
  subst hy ha
  refine spec_mono (div_floor_spec _ _ h) fun x hx => ?_
  rw [hx, hi, wInv, nats_length]; rfl
theorem tan_val : ∀ r < 10, (weights.TAN.val[r]!).val = tanN (r + 1) := by
  unfold weights.TAN; decide
theorem cumulants_spec (m : Slice U8) (hm : m.val.length ≤ 12) : weights.cumulants m
    ⦃ c => c.val.length = 11 ∧ ∀ r, 1 ≤ r → r < 11 → c.val.getD r 0 = cCoef (nats m.val) r ⦄ := by
  simp only [weights.cumulants, ext.big, bind_tc_ok]
  step as ⟨c0, h0⟩
  unfold weights.cumulants_loop
  refine span_loop stepsSize _ (fun i (s : alloc.vec.Vec ℤ × ℤ) => s.1.val.length = i ∧ s.2 = ((2 * (i - 1)).factorial : ℕ) ∧
    ∀ r, 1 ≤ r → r < i → s.1.val.getD r 0 = cCoef (nats m.val) r) _ _ _ (c0, _)
    ⟨by simp [h0], rfl, fun r a b => by simp at b; omega⟩ ?_ ?_
  · rintro r it it' ⟨c, f⟩ h1 hr e ⟨l, hf, hc⟩
    have h1 : 1 ≤ r.val := h1
    have hr : r.val < 11 := hr
    dsimp only at l hf hc
    simp only [weights.cumulants_loop.body, e, bind_tc_ok, ext.big, ext.mul, unit_eq, Std.lift]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step with at_spec as ⟨t, ht⟩
    refine spec_bind (moment_spec m r hm (by omega)) fun a ha => ?_
    step as ⟨i8, e8⟩
    have e8 : i8.val = m.val.length + 1 := by simpa using e8
    have : r.val * i8.val ≤ 10 * 13 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i9, e9⟩
    refine spec_bind (pow4_spec i9 (by omega)) fun y hy => ?_
    have ef : f * (((UScalar.cast .U64 i1).val : ℤ) * (UScalar.cast .U64 i3).val) = ((2 * r.val).factorial : ℕ) := by
      rw [cast64, cast64, hf, e1, e0, e3]
      obtain ⟨k, hk⟩ : ∃ k, r.val = k + 1 := ⟨r.val - 1, by omega⟩
      rw [hk, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.add_sub_cancel,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [ef]
    refine spec_bind (div_floor_spec _ _ (by rw [hy]; positivity)) fun x hx => ?_
    step as ⟨c1, h1'⟩
    refine .inl ⟨_, rfl, by simp [h1', l], by simp, fun k a b => ?_⟩
    dsimp only
    rw [h1']
    by_cases q : k < r.val
    · rw [List.getD_append _ _ _ _ (by omega)]; exact hc k a q
    · obtain rfl : k = r.val := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), l, Nat.sub_self, List.getD_cons_zero, hx, hy, ha, ht, e5,
        tan_val _ (by omega), e9, e8, cCoef, nats_length, show r.val - 1 + 1 = r.val by omega]
  · rintro it it' ⟨c, f⟩ e h
    simp only [weights.cumulants_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.1, h.2.2⟩

theorem convolve_spec (c d : Slice ℤ) (n : Usize) (f : ℕ → ℤ) (h2 : 2 ≤ n.val) (hn : n.val < 11) (hl : c.val.length = 11)
    (hc : ∀ r, 1 ≤ r → r < 11 → c.val.getD r 0 = f r) (hd : d.val.length = n.val) : weights.convolve c d n
      ⦃ x => x = ((List.range' 2 (n.val - 1)).map fun r : ℕ => (r : ℤ) * mulF (f r) (d.val.getD (n.val - r) 0)).sum ⦄ := by
  simp only [weights.convolve, ext.big, bind_tc_ok]
  step as ⟨i, hi⟩
  unfold weights.convolve_loop
  refine span_loop stepsSize _ (fun i (s : ℤ) =>
    Is s ((List.range' 2 (i - 2)).map fun r : ℕ => (r : ℤ) * mulF (f r) (d.val.getD (n.val - r) 0)).sum) _ _ _ _ rfl ?_ ?_
  · rintro r it it' s h1 hr e hs
    have h1 : 2 ≤ r.val := h1
    simp only [weights.convolve_loop.body, e, bind_tc_ok, ext.big, ext.mul, ext.add, product_eq, Std.lift]
    step with cell_spec' as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step with cell_spec' as ⟨b, hb⟩
    refine .inl ⟨_, rfl, ?_⟩
    unfold Is at hs ⊢
    rw [show r.val + 1 - 2 = r.val - 2 + 1 by omega, List.range'_concat, List.map_append, List.sum_append, ← hs,
      show 2 + 1 * (r.val - 2) = r.val by omega, cast64, ha, hb, hj, hc _ (by omega) (by omega)]
    simp
  · rintro it it' s e hs
    simp only [weights.convolve_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [show max (2#usize).val i.val - 2 = n.val - 1 by simp; omega] at hs
/-- One turn of the recursion for d. -/
def dStep (m : List ℕ) (d : List ℤ) (n : ℕ) : List ℤ :=
  d ++ [Int.fdiv (((List.range' 2 (n - 1)).map fun r : ℕ => (r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0)).sum) (n : ℤ)]
theorem series_spec (c : Slice ℤ) (m : List ℕ) (hl : c.val.length = 11)
    (hc : ∀ r, 1 ≤ r → r < 11 → c.val.getD r 0 = cCoef m r) : weights.series c ⦃ d => d.val = dList m ∧ d.val.length = 11 ⦄ := by
  simp only [weights.series, ext.big, unit_eq, bind_tc_ok]
  step as ⟨d0, h0⟩
  step as ⟨d1, h1⟩
  unfold weights.series_loop
  refine span_loop stepsSize _ (fun i (s : alloc.vec.Vec ℤ) => s.val.length = i ∧
    s.val = (List.range' 2 (i - 2)).foldl (dStep m) [one, 0]) _ _ _ _ ⟨by simp [h1, h0], by simp [h1, h0]⟩ ?_ ?_
  · rintro n it it' d a b e ⟨l, hd⟩
    have a : 2 ≤ n.val := a
    have b : n.val < 11 := b
    simp only [weights.series_loop.body, e, bind_tc_ok, ext.big, Std.lift]
    refine spec_bind (convolve_spec c _ n _ a b hl hc (by rw [deref_val]; exact l)) fun x hx => ?_
    refine spec_bind (div_floor_spec _ _ (by rw [cast64]; omega)) fun y hy => ?_
    step as ⟨d', h'⟩
    refine .inl ⟨_, rfl, by simp [h', l], ?_⟩
    rw [fold_step _ _ a, ← hd, h', hy, hx, cast64, deref_val]; rfl
  · rintro it it' d e h
    simp only [weights.series_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.2, h.1⟩
/-- One term of the series of exp. -/
def qStep (w : ℤ) (qt : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  (qt.1 + Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ)), Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ)))
theorem decay_spec (w : ℤ) : weights.decay w ⦃ q => q = qExp w ⦄ := by
  simp only [weights.decay, unit_eq, bind_tc_ok, weights.decay_loop]
  refine span_loop steps64 _ (fun i (s : ℤ × ℤ) => Is s ((List.range' 1 (i - 1)).foldl (qStep w) (one, one))) _ _ _ (one, one) rfl ?_ ?_
  · rintro i it it' ⟨q, t⟩ a b e hs
    have a : 1 ≤ i.val := a
    have b : i.val < 81 := b
    simp only [weights.decay_loop.body, e, bind_tc_ok, ext.big, ext.sub, ext.add, product_eq]
    step as ⟨j, hj⟩
    refine spec_bind (div_floor_spec _ _ (by omega)) fun y hy => ?_
    rw [spec_ok]
    refine .inl ⟨_, rfl, ?_⟩
    unfold Is at hs ⊢
    rw [fold_step _ _ a, ← hs, hy, hj, qStep]; simp
  · rintro it it' ⟨q, t⟩ e hs
    simp only [weights.decay_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, congrArg Prod.fst hs⟩
theorem term_spec (s : ℤ) (d : Slice ℤ) (n : U64) (h : ℤ) (hn : n.val < 20) (hd : d.val.length = 11) : weights.term s d n h
    ⦃ r => r = if n.val % 2 = 1 then s + (-1) ^ ((n.val + 1) / 2) * mulF (d.val.getD ((n.val + 1) / 2) 0) h else s ⦄ := by
  simp only [weights.term, ext.sub, ext.add, product_eq, bind_tc_ok, Std.lift]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hk : (UScalar.cast .Usize j).val = n.val / 2 + 1 := by
    rw [UScalar.cast_val_eq, hj, hi]; exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; scalar_tac)
  generalize UScalar.cast .Usize j = k at hk
  step as ⟨a, ha⟩
  split
  · rename_i c
    have c : n.val % 4 = 1 := by rw [← ha, c]; rfl
    step with cell_spec' as ⟨x, hx⟩
    rw [if_pos (by omega), Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), hx, hk, show (n.val + 1) / 2 = n.val / 2 + 1 by omega]
    ring
  rename_i c
  have c : n.val % 4 ≠ 1 := fun e => c (UScalar.eq_of_val_eq (by rw [ha, e]; rfl))
  step as ⟨b, hb⟩
  split
  · rename_i c'
    have c' : n.val % 4 = 3 := by rw [← hb, c']; rfl
    step with cell_spec' as ⟨x, hx⟩
    rw [if_pos (by omega), Even.neg_one_pow (Nat.even_iff.2 (by omega)), hx, hk, show (n.val + 1) / 2 = n.val / 2 + 1 by omega]
    ring
  · rename_i c'
    have c' : n.val % 4 ≠ 3 := fun e => c' (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
    rw [spec_ok, if_neg (by omega)]
/-- One turn of the Hermite recursion. -/
def sStep (w : ℤ) (d : List ℤ) (g : ℕ) (st : ℤ × ℤ × ℤ) (n : ℕ) : ℤ × ℤ × ℤ :=
  let h2 := mulF ((g : ℤ) * st.2.1 - (n : ℤ) * st.1) w
  (st.2.1, h2, if n % 2 = 1 then st.2.2 + (-1) ^ ((n + 1) / 2) * mulF (d.getD ((n + 1) / 2) 0) h2 else st.2.2)
theorem hermite_spec (w : ℤ) (d : Slice ℤ) (g : U64) (hd : d.val.length = 11) :
    weights.hermite w d g ⦃ s => s = sHerm w d.val g.val ⦄ := by
  simp only [weights.hermite, unit_eq, ext.big, ext.mul, bind_tc_ok, weights.hermite_loop]
  refine span_loop steps64 _ (fun i (s : ℤ × ℤ × ℤ) =>
    Is s ((List.range' 1 (i - 1)).foldl (sStep w d.val g.val) (one, (g.val : ℤ) * w, one))) _ _ _ (one, _, one) rfl ?_ ?_
  · rintro n it it' ⟨h0, h1, s⟩ a b e hs
    have a : 1 ≤ n.val := a
    have b : n.val < 20 := b
    simp only [weights.hermite_loop.body, e, bind_tc_ok, ext.big, ext.sub, ext.mul, product_eq]
    refine spec_bind (term_spec _ d n _ b hd) fun y hy => ?_
    rw [spec_ok]
    refine .inl ⟨_, rfl, ?_⟩
    unfold Is at hs ⊢
    rw [fold_step _ _ a, ← hs, hy, sStep]
  · rintro it it' ⟨h0, h1, s⟩ e hs
    simp only [weights.hermite_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, congrArg (·.2.2) hs⟩
theorem inside_spec (num den : U64) (j : Usize) (g : U64) (hj : j.val ≤ 12) (hg : g.val < 256) :
    weights.inside num den j g ⦃ r => r = inCut num.val den.val j.val g.val ⦄ := by
  have en := core.convert.num.FromU128U64.from_val_eq num
  have ed := core.convert.num.FromU128U64.from_val_eq den
  have eg := core.convert.num.FromU128U64.from_val_eq g
  have bn : num.val < 2 ^ 64 := num.bv.isLt
  have bd : den.val < 2 ^ 64 := den.bv.isLt
  simp only [weights.inside, Std.lift, bind_tc_ok]
  generalize core.convert.num.FromU128U64.from num = n at en ⊢
  generalize core.convert.num.FromU128U64.from den = d at ed ⊢
  generalize core.convert.num.FromU128U64.from g = x at eg ⊢
  have p : x.val * x.val ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have q : 4 ^ j.val ≤ 4 ^ 12 := Nat.pow_le_pow_right (by decide) hj
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = 4 ^ j.val := by
    rw [e4, e3, Nat.shiftLeft_eq, pow_mul, Nat.mod_eq_of_lt] <;> simp [U128.size, U128.numBits]; omega
  have r : i2.val * i4.val ≤ 255 * 255 * 4 ^ 12 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, e5⟩
  have : i5.val * d.val ≤ 255 * 255 * 4 ^ 12 * 2 ^ 64 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i7, e7⟩
  step as ⟨i9, e9⟩
  rw [inCut, decide_eq_decide]
  show i7.val ≤ i9.val ↔ _
  rw [e7, e5, e2, e4, e9, en, ed, eg, sq]

theorem masses_spec (num den : U64) (j : Usize) (d : Slice ℤ) (m : List ℕ) (hj : j.val = m.length) (few : m.length ≤ 12)
    (hd : d.val = dList m) (hl : d.val.length = 11) :
    weights.masses num den j (wInv num.val den.val m) d ⦃ p => p.val = pList num.val den.val m ⦄ := by
  unfold weights.masses
  refine spec_bind (decay_spec _) fun q hq => ?_
  rw [hq]
  simp only [unit_eq, ext.copy, product_eq, bind_tc_ok, weights.masses_loop]
  refine span_loop steps64 _ (fun i (s : ℤ × ℤ × alloc.vec.Vec ℤ × Bool) => s.2.2.1.val.length = i ∧
    (s.1, s.2.1, !s.2.2.2, s.2.2.1.val.reverse) = (List.range' 0 (i - 0)).foldl (WAll.stepP num.val den.val m)
      (one, qExp (wInv num.val den.val m), false, [])) _ _ _ (one, _, _, true) ⟨rfl, rfl⟩ ?_ ?_
  · rintro g it it' ⟨e, a, p, live⟩ - b he ⟨l, hs⟩
    have b : g.val < 256 := b
    dsimp only at l hs
    rw [fold_step _ _ (Nat.zero_le _), ← hs]
    simp only [weights.masses_loop.body, he, bind_tc_ok, ext.big, ext.mul, product_eq, Std.lift]
    refine spec_bind (Pₘ := fun r => r = (live && inCut num.val den.val m.length g.val)) ?_ fun lv hlv => ?_
    · cases live
      · simp
      · simpa [hj] using inside_spec num den j g (by omega) b
    cases lv
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨p1, h1⟩
      refine .inl ⟨_, rfl, by simp [h1, l], ?_⟩
      rw [WAll.stepP, if_pos (by
        dsimp only; revert hlv; cases live <;> cases inCut num.val den.val m.length g.val <;> decide)]
      simp [h1]
    · simp only [if_true]
      refine spec_bind (hermite_spec _ d g hl) fun s hs' => ?_
      have ez : (core.convert.num.FromU64Bool.from (decide (g = 0#u64))).val = if g.val = 0 then 1 else 0 := by
        by_cases z : g = 0#u64
        · subst z; rfl
        · rw [decide_eq_false z, if_neg fun e : g.val = 0 => z (UScalar.eq_of_val_eq e)]; rfl
      generalize core.convert.num.FromU64Bool.from (decide (g = 0#u64)) = z at ez ⊢
      have : z.val ≤ 1 := by split_ifs at ez <;> omega
      step as ⟨k, hk⟩
      step as ⟨p1, h1⟩
      refine .inl ⟨_, rfl, by simp [h1, l], ?_⟩
      have : (k.val : ℤ) = if g.val = 0 then 1 else 2 := by split_ifs at ez ⊢ <;> omega
      rw [WAll.stepP, if_neg (by
        dsimp only; revert hlv; cases live <;> cases inCut num.val den.val m.length g.val <;> decide)]
      simp [h1, hs', hd, this]
  · rintro it it' ⟨e, a, p, live⟩ he ⟨l, hs⟩
    simp only [weights.masses_loop.body, he, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [WAll.pList_eq, List.range_eq_range']
    have e : max (0#u64).val (256#u64).val - 0 = 256 := rfl
    rw [e] at hs
    generalize List.foldl _ _ _ = st at hs ⊢
    subst hs
    exact (List.reverse_reverse _).symm
theorem total_spec (p : Slice ℤ) : weights.total p ⦃ s => s = p.val.sum ⦄ := by
  simp only [weights.total, ext.big, bind_tc_ok, weights.total_loop]
  refine range_loop _ p.val.length (fun i (s : ℤ) => Is s (p.val.take i).sum) _ _ _ (by simp) (by simp) (by simp [Is]) ?_ ?_
  · rintro g it it' s hg e hs
    simp only [weights.total_loop.body, e, bind_tc_ok, ext.add]
    step as ⟨x, hx⟩
    exact ⟨_, rfl, by unfold Is at hs ⊢; rw [List.sum_take_succ _ _ hg, hs, hx]⟩
  · rintro it s e hs
    simp only [weights.total_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_length] at hs⟩
theorem moment_le (m : List ℕ) (small : ∀ l, m.getD l 0 ≤ 14) : Asum m 1 ≤ 5 * 4 ^ m.length := by
  rw [Asum, range_sum]
  induction m.length with
  | zero => simp
  | succ n ih =>
    have : (m.getD n 0 : ℤ) * 4 ^ n ≤ 14 * 4 ^ n := mul_le_mul_of_nonneg_right (by exact_mod_cast small n) (by positivity)
    have : (0 : ℤ) < 4 ^ n := by positivity
    rw [sum_range_succ, one_mul, pow_succ]; omega
/-- The variance that the ladder leaves to the table is positive. -/
theorem left_pos {num den : ℕ} (h : Allowed (num, den)) : (0 : ℤ) < 4 * num - den * Asum (ladder num den) 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  dsimp only at h0 h1 h2
  rcases Nat.eq_zero_or_pos (ladderJ num den) with hj | hj
  · rw [List.eq_nil_of_length_eq_zero (by rw [ladder_len, hj] : (ladder num den).length = 0)]
    simp [Asum]; omega
  · have a : (124 : ℝ) * (den * 4 ^ ladderJ num den) < num := (WAll.w_j1 h0 h2 hj).2.2
    have a : (124 : ℤ) * (den * 4 ^ ladderJ num den) < num := by exact_mod_cast a
    have b := mul_le_mul_of_nonneg_left (moment_le _ (ladder_small num den)) (Int.natCast_nonneg den)
    rw [ladder_len] at b
    have : (0 : ℤ) ≤ den * 4 ^ ladderJ num den := by positivity
    nlinarith
theorem masses_pos {num den : ℕ} (h : Allowed (num, den)) :
    (pList num den (ladder num den)).length = 256 ∧ 0 < (pList num den (ladder num den)).sum := by
  obtain ⟨w0, w4⟩ := WAll.wrange num den h.1 h.2.1 h.2.2
  have s := WAll.spos num den h.1 h.2.1 h.2.2
  obtain ⟨rest, e, l, p⟩ := WAll.pList_shape num den _ (WAll.qpos _ w0 w4) s
  have := s 0 (by decide) (by simp [inCut])
  have := List.sum_nonneg p
  rw [e, List.length_cons, l, List.sum_cons]
  exact ⟨rfl, by omega⟩
theorem scaled_spec (p : alloc.vec.Vec ℤ) (sum : ℤ) (n : List ℤ) (hn : WeightsOK n) (hp : p.val.length = 256) (hs : sum ≠ 0)
    (he : ∀ g, 1 ≤ g → g < 256 → n.getD g 0 = Int.fdiv (p.val.getD g 0 * 2 ^ 104) sum) (out : Array U128 256#usize) :
    weights.weights_loop ⟨1#usize, 256#usize⟩ p sum out 0#u128 ⦃ r => (∀ g, 1 ≤ g → g < 256 → ((r.1.val[g]!).val : ℤ) = n.getD g 0) ∧
      (r.2.val : ℤ) + n.getD 0 0 = 2 ^ 104 ⦄ := by
  have tk (i : ℕ) : (n.take i).sum ≤ 2 ^ 104 := by
    rw [← hn.2.2]
    conv_rhs => rw [← List.take_append_drop i n, List.sum_append]
    refine le_add_of_nonneg_right (List.sum_nonneg fun x hx => ?_)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hx)
    exact List.getD_eq_getElem _ _ hj ▸ hn.2.1 j (hn.1 ▸ hj)
  have n0 := hn.2.1 0 (by decide)
  have t1 : ((0 : ℕ) : ℤ) + n.getD 0 0 = (n.take 1).sum := by cases n <;> simp
  unfold weights.weights_loop
  refine span_loop stepsSize _ (fun i (r : Array U128 256#usize × U128) =>
    (∀ g, 1 ≤ g → g < i → ((r.1.val[g]!).val : ℤ) = n.getD g 0) ∧ (r.2.val : ℤ) + n.getD 0 0 = (n.take i).sum) _ _ _ (out, 0#u128)
    ⟨fun g a b => by simp at b; omega, t1⟩ ?_ ?_
  · rintro g it it' ⟨o, rest⟩ a b e ⟨h1, h2⟩
    have a : 1 ≤ g.val := a
    have b : g.val < 256 := b
    dsimp only at h1 h2
    have t := List.sum_take_succ n g.val (hn.1 ▸ b)
    rw [← List.getD_eq_getElem _ 0] at t
    have u := tk (g.val + 1)
    have v := hn.2.1 g.val b
    simp only [weights.weights_loop.body, e, bind_tc_ok, ext.shl, weights.WB]
    step as ⟨x, hx⟩
    refine spec_bind (div_floor_spec _ _ hs) fun y hy => ?_
    have ey : @Eq ℤ y (n.getD g.val 0) := by rw [hy, he _ a b, hx, List.getD_eq_getElem]; rfl
    have : (0 : ℤ) ≤ rest.val := Int.natCast_nonneg _
    rw [ext.word, if_pos (by omega), bind_tc_ok]
    have ew : (((⟨BitVec.ofNat 128 y.toNat⟩ : U128).val : ℕ) : ℤ) = y := by
      show (((BitVec.ofNat 128 y.toNat).toNat : ℕ) : ℤ) = _
      rw [BitVec.toNat_ofNat]; omega
    generalize (⟨BitVec.ofNat 128 y.toNat⟩ : U128) = z at ew
    step with put_spec as ⟨o1, ho⟩
    step with at_spec as ⟨z', hz⟩
    rw [ho, if_pos rfl] at hz
    subst hz
    step as ⟨r1, hr⟩
    refine .inl ⟨_, rfl, fun k c d => ?_, by dsimp only; omega⟩
    dsimp only
    rw [ho]
    split_ifs with q
    · rw [q, ew, ey]
    · exact h1 k c (by omega)
  · rintro it it' ⟨o, rest⟩ e ⟨h1, h2⟩
    simp only [weights.weights_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, h2.trans ?_⟩
    rw [List.take_of_length_le (by rw [hn.1]; simp), hn.2.2]
theorem weights_spec (num den : U64) (m : Slice U8) (h : Allowed (num.val, den.val)) (hm : nats m.val = ladder num.val den.val) :
    weights.weights num den m ⦃ n => ∀ g < 256, ((n.val[g]!).val : ℤ) = (weights num.val den.val).getD g 0 ⦄ := by
  have lm : m.val.length = (ladder num.val den.val).length := by rw [← hm, nats_length]
  have few : (ladder num.val den.val).length ≤ 12 := by rw [ladder_len]; exact ladderJ_le h
  have ok' := WAll.weightsOK_all _ _ h.1 h.2.1 h.2.2
  obtain ⟨lp, sp⟩ := masses_pos h
  unfold weights.weights
  refine spec_bind (inverse_spec num den m (by omega) (by rw [hm]; exact (left_pos h).ne')) fun w hw => ?_
  refine spec_bind (cumulants_spec m (by omega)) fun c hc => ?_
  refine spec_bind (series_spec _ _ (by rw [deref_val]; exact hc.1) (by rw [deref_val]; exact hc.2)) fun d hd => ?_
  rw [hw, hm]
  rw [hm] at hd
  refine spec_bind (masses_spec num den _ _ _ (by simpa using lm) few (by rw [deref_val]; exact hd.1) (by rw [deref_val]; exact hd.2)) fun p hp => ?_
  refine spec_bind (total_spec _) fun s hs => ?_
  have hs : s = (pList num.val den.val (ladder num.val den.val)).sum := by rw [hs, deref_val, hp]
  refine spec_bind (scaled_spec p s _ ok' (hp ▸ lp) (by rw [hs]; exact sp.ne') (fun g a b => ?_) _) ?_
  · obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [weights, weightsOf, List.getD_cons_succ, hp, hs, List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_drop]
    simp only [Nat.add_comm 1 g]
  rintro ⟨o, rest⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  have n0 := ok'.2.1 0 (by decide)
  unfold weights.WB
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 104 := by rw [hi]; simp [U128.size, U128.numBits]
  step as ⟨j, hj⟩
  refine spec_mono (put_spec _ _ _ (by simp)) fun r hr g hg => ?_
  rw [hr]
  split_ifs with q
  · obtain rfl : g = 0 := q
    omega
  · exact h1 g (Nat.pos_of_ne_zero q) hg
end Refine.Gauss
