import Refine.RangeKeys.Proof.Loops
/-! # share.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
attribute [local step] lot_len

theorem size64 : UScalar.size .U64 = 18446744073709551616 := Refine.Mldsa.size64
theorem cast64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by simp
/-- s + a b in words of 64 bits, with no wrap. -/
theorem wide_mul_add (s : U64) (a b : U32) (ha : a.val < q) (hb : b.val < q) (hs : s.val < 2 ^ 62) :
    (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))).val =
      s.val + a.val * b.val ∧ a.val * b.val < 2 ^ 46 := by
  have h : a.val * b.val < 2 ^ 46 := by
    rw [q_val] at ha hb
    calc a.val * b.val ≤ 8380416 * 8380416 := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 46 := by norm_num
  refine ⟨?_, h⟩
  simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq,
    UScalar.wrapping_mul_val_eq, size64, cast64]
  omega

@[step] theorem reduce_wide_spec (x : U64) (h : x.val < 2 ^ 61) :
    share.reduce_wide x ⦃ r => r.val < q ∧ (r.val : Fq) = x.val ⦄ := by
  unfold share.reduce_wide
  step as ⟨i, ei, _⟩
  simp only [lift, bind_tc_ok]
  have e1 : i.val = x.val / 2 ^ 32 := by rw [ei, Nat.shiftRight_eq_div_pow]
  have e2 : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod x.val 32
  have e3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul i 4193792#u64) (x &&& 4294967295#u64)).val =
      x.val / 2 ^ 32 * 4193792 + x.val % 2 ^ 32 := by
    simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq,
      UScalar.wrapping_mul_val_eq, size64, e1, e2]
    simp only [UScalar.ofNatCore_val_eq]
    omega
  refine spec_mono (reduce_q _ (by omega)) fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, e3, ZMod.natCast_eq_natCast_iff', q_val]
  omega

@[step] theorem inverse_spec (x : U32) (h : x.val < q) :
    share.inverse x ⦃ r => r.val < q ∧ (r.val : Fq) = (x.val : Fq)⁻¹ ⦄ := by
  unfold share.inverse share.inverse_loop
  have hQ := Refine.Mldsa.Q_val
  step as ⟨e, he⟩
  have inv : (x.val : Fq) ^ (q - 2) = (x.val : Fq)⁻¹ := by
    by_cases c : (x.val : Fq) = 0
    · rw [c, inv_zero, zero_pow (by decide)]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ]
      exact ZMod.pow_card_sub_one_eq_one c
  refine loop.spec_decr_nat (fun s => s.2.2.val)
    (fun s => s.1.val < q ∧ s.2.1.val < q ∧ (s.1.val : Fq) * (s.2.1.val : Fq) ^ s.2.2.val = (x.val : Fq)⁻¹) _ _ _ ?_
    ⟨show 1 < q by decide, h, by rw [← inv, he, hQ]; simp [q_val]⟩
  rintro ⟨r, b, k⟩ ⟨hr, hb, hk⟩
  dsimp only at hr hb hk ⊢
  unfold share.inverse_loop.body
  split
  · step as ⟨i, hi⟩
    have hk0 : 0 < k.val := by scalar_tac
    split
    · step with mul_q as ⟨r1, a1, a2⟩
      step with mul_q as ⟨b1, c1, c2⟩
      step as ⟨e1, d⟩
      refine ⟨a1, c1, ?_, by omega⟩
      have : k.val = 2 * e1.val + 1 := by scalar_tac
      rw [a2, c2, ← hk, this]; ring
    · simp only [bind_tc_ok]
      step with mul_q as ⟨b1, c1, c2⟩
      step as ⟨e1, d⟩
      refine ⟨hr, c1, ?_, by omega⟩
      have : k.val = 2 * e1.val := by scalar_tac
      rw [c2, ← hk, this]; ring
  · have : k.val = 0 := by scalar_tac
    exact (WP.spec_ok _).2 ⟨hr, by simpa [this] using hk⟩

theorem prod_erase_succ (f : ℕ → Fq) (j k : ℕ) : ∏ m ∈ (Finset.range (k + 1)).erase j, f m =
    (∏ m ∈ (Finset.range k).erase j, f m) * if k = j then 1 else f k := by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp), mul_one]
  · rw [Finset.erase_insert_of_ne ‹_›, Finset.prod_insert (by simp), mul_comm]

@[step] theorem weight_spec (p : Slice U32) (j : Usize) (x : U32) (hp : Red p.val) (hx : x.val < q)
    (hj : j.val < p.val.length) : share.weight p j x ⦃ r => r.val < q ∧ (r.val : Fq) = (lagrange (fq p.val) x.val)[j.val]! ⦄ := by
  unfold share.weight share.weight_loop
  dsimp only
  apply spec_bind (index_loop _ (fun k (s : U32 × U32) => s.1.val < q ∧ s.2.val < q ∧
      (s.1.val : Fq) = ∏ m ∈ (Finset.range k).erase j.val, ((x.val : Fq) - (fq p.val)[m]!) ∧
      (s.2.val : Fq) = ∏ m ∈ (Finset.range k).erase j.val, ((fq p.val)[j.val]! - (fq p.val)[m]!))
    (fun s : U32 × U32 => s.1.val < q ∧ s.2.val < q ∧
      (s.1.val : Fq) = ∏ m ∈ (Finset.range p.val.length).erase j.val, ((x.val : Fq) - (fq p.val)[m]!) ∧
      (s.2.val : Fq) = ∏ m ∈ (Finset.range p.val.length).erase j.val, ((fq p.val)[j.val]! - (fq p.val)[m]!))
    0#usize p.len (1#u32, 1#u32) (by simp) ⟨by decide, by decide, by simp, by simp⟩ ?_ ?_)
  · rintro ⟨a, b⟩ ⟨ha, hb, ea, eb⟩
    dsimp only at ha hb ea eb ⊢
    step as ⟨i, i1, i2⟩
    refine spec_mono (mul_q _ _ ha i1) fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2, i2, ea, eb, lagrange, range_map_get _ (by simpa using hj), fq_length]
  · rintro k it it' ⟨a, b⟩ h1 hn ⟨ha, hb, ea, eb⟩
    have hk : k.val < p.val.length := by simpa using h1
    have r1 := hp.get k.val
    have r2 := hp.get j.val
    dsimp only at ha hb ea eb
    unfold share.weight_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    show WP.spec (ite _ _ _) _
    split
    · have c : k.val ≠ j.val := by scalar_tac
      step as ⟨u, hu⟩
      have eu : u = p.val[k.val]! := by simp [hu, hk]
      step with sub_q as ⟨u1, a1, a2⟩
      step with mul_q as ⟨u2, b1, b2⟩
      step as ⟨v, hv⟩
      have ev : v = p.val[j.val]! := by simp [hv, hj]
      step as ⟨w, hw⟩
      have ew : w = p.val[k.val]! := by simp [hw, hk]
      step with sub_q as ⟨u3, c1, c2⟩
      step with mul_q as ⟨u4, d1, d2⟩
      refine ⟨_, rfl, b1, d1, ?_, ?_⟩
      · rw [prod_erase_succ, if_neg c, b2, a2, ea, fq_get, eu]
      · rw [prod_erase_succ, if_neg c, d2, c2, eb, fq_get p.val j.val, fq_get p.val k.val, ev, ew]
    · have c : k.val = j.val := by scalar_tac
      exact (WP.spec_ok _).2 ⟨_, rfl, ha, hb, by rw [prod_erase_succ, if_pos c, mul_one, ea],
        by rw [prod_erase_succ, if_pos c, mul_one, eb]⟩
  · rintro it it' ⟨a, b⟩ hn hs
    unfold share.weight_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[simp] theorem lagrange_len (p : Vals) (x : Fq) : (lagrange p x).length = p.length := by simp [lagrange]
@[simp] theorem blend_length (rows : List Vals) (w : Vals) (a n : ℕ) : (blend rows w a n).length = n := by simp [blend]

@[step] theorem lagrange_spec (p : Slice U32) (x : U32) (hp : Red p.val) (hx : x.val < q) :
    share.lagrange p x ⦃ r => Red r.val ∧ fq r.val = lagrange (fq p.val) x.val ⦄ := by
  unfold share.lagrange share.lagrange_loop
  refine spec_mono (push_loop _ (fun j (y : U32) => y.val < q ∧ (y.val : Fq) = (lagrange (fq p.val) x.val)[j]!) p.len _ rfl
    ?_ ?_) ?_
  · intro j it it' v h1 hn hl
    have hj : j.val < p.val.length := by simpa using h1
    unfold share.lagrange_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨y, y1, y2⟩
    step as ⟨v', hv⟩
    exact ⟨y, v', y1, y2, hv, rfl⟩
  · intro it it' v hn
    unfold share.lagrange_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rintro r ⟨hl, h⟩
    have hl' : r.val.length = p.val.length := by simpa using hl
    refine ⟨red_of_get fun i hi => (h i (by simpa [hl'] using hi)).1, list_ext! (by simp [hl']) fun i hi => ?_⟩
    rw [fq_get]; exact (h i (by simpa [hl'] using hi)).2

@[step] theorem add_scaled_spec (s : Slice U64) (row : Slice U32) (w : U32) (hr : Red row.val) (hw : w.val < q)
    (hl : s.val.length ≤ row.val.length) (hs : ∀ i < s.val.length, (s.val[i]!).val < 2 ^ 62) :
    share.add_scaled s row w ⦃ r => r.val.length = s.val.length ∧ ∀ i < s.val.length,
      (r.val[i]!).val = (s.val[i]!).val + (row.val[i]!).val * w.val ∧ (row.val[i]!).val * w.val < 2 ^ 46 ⦄ := by
  unfold share.add_scaled share.add_scaled_loop
  refine rewrite_loop _ (fun i (y : U64) => y.val = (s.val[i]!).val + (row.val[i]!).val * w.val ∧
    (row.val[i]!).val * w.val < 2 ^ 46) s ?_ ?_
  · intro k it it' x hk hn hx e
    unfold share.add_scaled_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨x', hx'⟩
    have eu : u = s.val[k.val]! := by rw [← e]; simp [hu, hx, hk]
    have ev : v = row.val[k.val]! := by simp [hv, show k.val < row.val.length by omega]
    obtain ⟨m1, m2⟩ := wide_mul_add u v w (ev ▸ hr.get _) hw (eu ▸ hs _ hk)
    exact ⟨_, x', by rw [m1, eu, ev], ev ▸ m2, by simp [hx'], rfl⟩
  · intro it it' v hn
    unfold share.add_scaled_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

theorem rowsOf_row (l : List (alloc.vec.Vec U32)) (j : ℕ) : (rowsOf l)[j]! = fq (l[j]!).val := by
  by_cases h : j < l.length
  · simp [rowsOf, h]
  · simp [rowsOf, h]; rfl
theorem AllRed.row {l : List (alloc.vec.Vec U32)} (h : AllRed l) (j : ℕ) : Red (l[j]!).val := by
  by_cases c : j < l.length
  · simpa [c] using h _ (List.getElem_mem c)
  · simp only [getElem!_neg l j c]; exact Red.nil

@[step] theorem blend_spec (rows : Slice (alloc.vec.Vec U32)) (w : Slice U32) (a n : Usize) (hr : AllRed rows.val) (hw : Red w.val)
    (h64 : w.val.length ≤ 64) (hl : w.val.length ≤ rows.val.length)
    (hn : ∀ j < w.val.length, a.val + n.val ≤ (rows.val[j]!).val.length) :
    share.blend rows w a n ⦃ r => Red r.val ∧ fq r.val = blend (rowsOf rows.val) (fq w.val) a.val n.val ⦄ := by
  unfold share.blend share.blend_loop0 share.blend_loop1
  step as ⟨s0, hs0⟩
  have hn' := hn
  clear hn
  let I (k : ℕ) (s : alloc.vec.Vec U64) : Prop := s.val.length = n.val ∧ ∀ i < n.val, (s.val[i]!).val ≤ k * (2 ^ 46 - 1) ∧
    ((s.val[i]!).val : Fq) = ∑ j ∈ Finset.range k, (fq w.val)[j]! * ((rowsOf rows.val)[j]!)[a.val + i]!
  apply spec_bind (index_loop _ I (I w.val.length) 0#usize w.len s0 (by simp) ?_ ?_ ?_)
  · rintro s ⟨h1, h2⟩
    apply spec_bind (push_loop _ (fun i (y : U32) => y.val < q ∧ (y.val : Fq) = (s.val[i]!).val) n _ rfl ?_ ?_)
    · rintro r ⟨l1, l2⟩
      step
      exact ⟨red_of_get fun i hi => (l2 i (l1 ▸ hi)).1, fq_eq_map l1 fun i hi => by
        rw [(l2 i hi).2, (h2 i hi).2, fq_length]⟩
    · intro i it it' v hi hn hv
      have := (h2 i hi).1
      unfold share.blend_loop1.body
      dsimp only
      simp only [hn, bind_tc_ok]
      step as ⟨u, hu⟩
      have eu : u = s.val[i.val]! := by simp [hu, h1, hi]
      step with reduce_q as ⟨y, y1, y2⟩
      step as ⟨v', hv'⟩
      exact ⟨y, v', y1, eu ▸ y2, hv', rfl⟩
    · intro it it' v hn
      unfold share.blend_loop1.body
      dsimp only
      simp only [hn, bind_tc_ok]
      exact (WP.spec_ok _).2 rfl
  · exact ⟨by simp [hs0], fun i hi => by simp [hs0, hi]⟩
  · rintro j it it' s h1 hn ⟨l1, l2⟩
    have hj : j.val < w.val.length := by simpa using h1
    have hb := hn' _ hj
    unfold share.blend_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨v, hv⟩
    have ev : v = rows.val[j.val]! := by simp [hv, show j.val < rows.val.length by omega]
    rw [← ev] at hb
    step as ⟨e, he⟩
    step as ⟨s1, hs1⟩
    step as ⟨u, hu⟩
    have eu : u = w.val[j.val]! := by simp [hu, hj]
    have es : s1.val = cut v.val a.val n.val := by rw [hs1, slice_eq_cut, he, Nat.add_sub_cancel_left]
    have rv : Red v.val := ev ▸ hr.row _
    have sv : s.slice.val = s.val := rfl
    apply spec_bind (add_scaled_spec _ s1 u (es ▸ rv.cut _ _) (eu ▸ hw.get _) (by rw [sv, l1, es, cut_length]; omega)
      (fun i hi => by have := (l2 i (l1 ▸ hi)).1; rw [sv]; omega))
    rintro s2 ⟨m1, m2⟩
    rw [sv, l1] at m1 m2
    refine (WP.spec_ok _).2 ⟨_, rfl, m1, fun i hi => ?_⟩
    obtain ⟨n1, n2⟩ := m2 i hi
    obtain ⟨k1, k2⟩ := l2 i hi
    refine ⟨by rw [vec_mk_val, Nat.add_mul]; omega, ?_⟩
    rw [vec_mk_val, n1, Finset.sum_range_succ, ← k2, rowsOf_row, ← ev, fq_get, fq_get, ← eu, es, cut_get _ _ _ _ hi]
    push_cast; ring
  · intro it it' s hn hs
    unfold share.blend_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem inner_spec (a b : Slice U32) (ha : Red a.val) (hb : Red b.val) (hl : a.val.length ≤ b.val.length)
    (h : a.val.length < 2 ^ 15) : share.inner a b ⦃ r => r.val < q ∧ (r.val : Fq) = inner (fq a.val) (fq b.val) ⦄ := by
  unfold share.inner share.inner_loop
  let I (k : ℕ) (s : U64) : Prop := s.val ≤ k * (2 ^ 46 - 1) ∧
    (s.val : Fq) = ∑ j ∈ Finset.range k, (fq a.val)[j]! * (fq b.val)[j]!
  apply spec_bind (index_loop _ I (I a.val.length) 0#usize a.len 0#u64 (by simp) ⟨by simp, by simp⟩ ?_ ?_)
  · rintro s ⟨h1, h2⟩
    refine spec_mono (reduce_wide_spec s (by omega)) fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2, h2, Spec.inner, fq_length]
  · rintro k it it' s h1 hn ⟨l1, l2⟩
    have hk : k.val < a.val.length := by simpa using h1
    unfold share.inner_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    have eu : u = a.val[k.val]! := by simp [hu, hk]
    have ev : v = b.val[k.val]! := by simp [hv, show k.val < b.val.length by omega]
    obtain ⟨m1, m2⟩ := wide_mul_add s u v (eu ▸ ha.get _) (ev ▸ hb.get _) (by omega)
    refine ⟨_, rfl, by omega, ?_⟩
    rw [m1, Finset.sum_range_succ, ← l2, fq_get, fq_get, ← eu, ← ev]; push_cast; rfl
  · intro it it' s hn hs
    unfold share.inner_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem every_spec (n : Usize) : share.every n ⦃ r => nats r.val = List.range n.val ⦄ := by
  unfold share.every share.every_loop
  refine spec_mono (push_loop _ (fun j (y : Usize) => y.val = j) n _ rfl ?_ ?_) ?_
  · intro j it it' v h1 hn hl
    unfold share.every_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨v', hv⟩
    exact ⟨j, v', rfl, hv, rfl⟩
  · intro it it' v hn
    unfold share.every_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rintro r ⟨hl, h⟩
    refine list_ext! (by simp [hl]) fun i hi => ?_
    have hi' : i < n.val := by simpa [hl] using hi
    rw [nats_get, h i hi']; simp [hi']

@[step] theorem weight_count_spec (r l : Usize) (h : r.val * (1314 + l.val) ≤ Usize.max) (h' : 1314 + l.val ≤ Usize.max) :
    share.weight_count r l ⦃ n => n.val = r.val * (1314 + l.val) ⦄ := by
  unfold share.weight_count
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  rw [hk, hj, hi]

@[step] theorem score_spec (v : Slice U32) (lots : Slice Usize) (a : Usize) (w : Slice U32) (r : Usize) (hv : Red v.val)
    (hw : Red w.val) (ha : a.val ≤ 1314) (hl : ∀ x ∈ lots.val, 1314 * (x.val + 1) ≤ v.val.length)
    (hr : (r.val + 1) * (1314 + lots.val.length) ≤ w.val.length) :
    share.score v lots a w r ⦃ y => y.val < q ∧ (y.val : Fq) = score (fq v.val) (nats lots.val) a.val (fq w.val) r.val ⦄ := by
  unfold share.score share.score_loop
  have hw' : w.val.length ≤ Usize.max := w.property
  have hv' : v.val.length ≤ Usize.max := v.property
  rw [Nat.add_mul, one_mul] at hr
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = 1314 + lots.val.length := by rw [h2, h1]; simp
  step as ⟨base, hbase⟩
  rw [e2] at hbase
  let I (k : ℕ) (y : U32) : Prop := y.val < q ∧ (y.val : Fq) = ∑ j ∈ Finset.range k, (fq w.val)[base.val + 1314 + j]! *
    inner (cut (fq v.val) (1314 * (nats lots.val)[j]! + a.val) (1314 - a.val)) (cut (fq w.val) (base.val + a.val) (1314 - a.val))
  refine spec_mono (index_loop _ I (I lots.val.length) 0#usize lots.len 0#u32 (by simp) ⟨by decide, by simp⟩ ?_ ?_) ?_
  · rintro j it it' y hj' hn ⟨l1, l2⟩
    have hj : j.val < lots.val.length := by simpa using hj'
    unfold share.score_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨x, hx⟩
    have bx : 1314 * (x.val + 1) ≤ v.val.length := hl x (hx ▸ List.getElem_mem hj)
    have ex : (nats lots.val)[j.val]! = x.val := by rw [nats_get]; simp [hx, hj]
    step as ⟨c1, hc1⟩
    step as ⟨p, hp⟩
    step as ⟨p1, hp1⟩
    step as ⟨c2, hc2⟩
    step as ⟨p2, hp2⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨p3, hp3⟩
    step as ⟨c3, hc3⟩
    step as ⟨p4, hp4⟩
    step as ⟨t, ht, ht'⟩
    have es : s.val = cut v.val (1314 * x.val + a.val) (1314 - a.val) := by
      rw [hs, slice_eq_cut, hp1, hp2, hp, hc1, hc2]; congr 1; omega
    have et : t.val = cut w.val (base.val + a.val) (1314 - a.val) := by
      rw [ht, slice_eq_cut, hp3, hp4, hc3]; congr 1; omega
    apply spec_bind (inner_spec s t (es ▸ hv.cut _ _) (et ▸ hw.cut _ _) (by simp [es, et]; omega) (by simp [es]; omega))
    rintro part ⟨n1, n2⟩
    step as ⟨c4, hc4⟩
    step as ⟨p5, hp5⟩
    step as ⟨p6, hp6⟩
    step as ⟨u, hu⟩
    have eu : u = w.val[base.val + 1314 + j.val]! := by
      rw [hu, getElem!_pos w.val _ (by omega)]; congr 1; omega
    have ru : u.val < q := eu ▸ hw.get _
    step with mul_q as ⟨m, m1, m2⟩
    step with add_q as ⟨z, z1, z2⟩
    refine ⟨_, rfl, z1, ?_⟩
    rw [z2, m2, n2, l2, Finset.sum_range_succ, ex, es, et, fq_cut, fq_cut, fq_get w.val, eu]
  · intro it it' s hn hs
    unfold share.score_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro y ⟨l1, l2⟩
    exact ⟨l1, by rw [l2, score, nats_length, hbase]⟩

theorem zipWith_get {f : Fq → Fq → Fq} {a b : Vals} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  simp [ha, hb]

@[step] theorem add_values_spec (a b : Slice U32) (ha : Red a.val) (hb : Red b.val) (hl : a.val.length ≤ b.val.length) :
    share.add_values a b ⦃ r => Red r.val ∧ r.val.length = a.val.length ∧ fq r.val = addVals (fq a.val) (fq b.val) ⦄ := by
  unfold share.add_values share.add_values_loop
  refine spec_mono (rewrite_loop _ (fun i (y : U32) => y.val < q ∧ (y.val : Fq) = (a.val[i]!).val + (b.val[i]!).val) a ?_ ?_) ?_
  · intro k it it' x hk hn hx e
    unfold share.add_values_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have eu : u = a.val[k.val]! := by rw [← e]; simp [hu, hx, hk]
    have ev : v = b.val[k.val]! := by simp [hv, show k.val < b.val.length by omega]
    have ru : u.val < q := eu ▸ ha.get _
    have rv : v.val < q := ev ▸ hb.get _
    step with add_q as ⟨y, y1, y2⟩
    step as ⟨x', hx'⟩
    exact ⟨y, x', y1, by rw [y2, eu, ev], by simp [hx'], rfl⟩
  · intro it it' v hn
    unfold share.add_values_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rintro r ⟨h1, h2⟩
    refine ⟨red_of_get fun i hi => (h2 i (h1 ▸ hi)).1, h1, list_ext! (by simp [addVals, h1, hl]) fun i hi => ?_⟩
    have hi' : i < a.val.length := by simpa [h1] using hi
    rw [addVals, zipWith_get (by simpa using hi') (by simp; omega), fq_get, fq_get, fq_get, (h2 i hi').2]

@[step] theorem sub_values_spec (a b : Slice U32) (ha : Red a.val) (hb : Red b.val) (hl : a.val.length ≤ b.val.length) :
    share.sub_values a b ⦃ r => Red r.val ∧ r.val.length = a.val.length ∧ fq r.val = subVals (fq a.val) (fq b.val) ⦄ := by
  unfold share.sub_values share.sub_values_loop
  refine spec_mono (rewrite_loop _ (fun i (y : U32) => y.val < q ∧ (y.val : Fq) = (a.val[i]!).val - (b.val[i]!).val) a ?_ ?_) ?_
  · intro k it it' x hk hn hx e
    unfold share.sub_values_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have eu : u = a.val[k.val]! := by rw [← e]; simp [hu, hx, hk]
    have ev : v = b.val[k.val]! := by simp [hv, show k.val < b.val.length by omega]
    have ru : u.val < q := eu ▸ ha.get _
    have rv : v.val < q := ev ▸ hb.get _
    step with sub_q as ⟨y, y1, y2⟩
    step as ⟨x', hx'⟩
    exact ⟨y, x', y1, by rw [y2, eu, ev], by simp [hx'], rfl⟩
  · intro it it' v hn
    unfold share.sub_values_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rintro r ⟨h1, h2⟩
    refine ⟨red_of_get fun i hi => (h2 i (h1 ▸ hi)).1, h1, list_ext! (by simp [subVals, h1, hl]) fun i hi => ?_⟩
    have hi' : i < a.val.length := by simpa [h1] using hi
    rw [subVals, zipWith_get (by simpa using hi') (by simp; omega), fq_get, fq_get, fq_get, (h2 i hi').2]

end Refine.RangeKeys
