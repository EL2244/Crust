import Refine.RimeStamped.Abs
/-! # narrow.rs: the pivots -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Narrow
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Common hiding fixed
abbrev Entry := Array I64 2#usize
/-- The real and the imaginary part of the entry at place j. -/
def re (t : List Entry) (j : ℕ) : ℤ := ((t[j]!).val[0]!).val
def im (t : List Entry) (j : ℕ) : ℤ := ((t[j]!).val[1]!).val
theorem two (a : Entry) : a.index_usize 0#usize ⦃ x => x = a.val[0]! ⦄ ∧ a.index_usize 1#usize ⦃ x => x = a.val[1]! ⦄ :=
  ⟨array_index a _ (by decide), array_index a _ (by decide)⟩
theorem two_eq (a : Entry) : a.index_usize 0#usize = ok a.val[0]! ∧ a.index_usize 1#usize = ok a.val[1]! := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (two a).1
  obtain ⟨_, e', rfl⟩ := spec_imp_exists (two a).2
  exact ⟨e, e'⟩
theorem shl (x : I64) (y : I32) (n : ℕ) (hy : y.val = n) (hn : n < 64) (h : |x.val| * 2 ^ n < 2 ^ 63) : x <<< y ⦃ z => z.val = x.val * 2 ^ n ⦄ := by
  refine spec_mono (IScalar.ShiftLeft_IScalar_spec x y (by omega) (by simp; omega)) fun z ⟨hz, _⟩ => ?_
  have : IScalar.toNat y = n := by simp [IScalar.toNat, hy]
  have b : |x.val * 2 ^ n| < 2 ^ 63 := by rwa [abs_mul, abs_of_pos (a := (2 : ℤ) ^ n) (by positivity)]
  rw [hz, this, Int.shiftLeft_eq]
  rw [abs_lt] at b
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem shr (x : I64) (y : I32) (n : ℕ) (hy : y.val = n) (hn : n < 64) : x >>> y ⦃ z => z.val = x.val / 2 ^ n ⦄ := by
  refine spec_mono (IScalar.ShiftRight_IScalar_spec x y (by omega) (by simp; omega)) fun z ⟨hz, _⟩ => ?_
  have : IScalar.toNat y = n := by simp [IScalar.toNat, hy]
  rw [hz, this, Scalar.shr_eq]
theorem mul64 {x y : I64} (h : |x.val * y.val| < 2 ^ 63) : x * y ⦃ z => z.val = x.val * y.val ⦄ :=
  I64.mul_spec (by rw [abs_lt] at h; scalar_tac) (by rw [abs_lt] at h; scalar_tac)

theorem floor_div_spec (x d : I64) (hd : 0 < d.val) : narrow.floor_div x d ⦃ r => r.val = x.val / d.val ⦄ := by
  have cast (y : I64) (h : 0 ≤ y.val) : ((IScalar.hcast .U64 y).val : ℤ) = y.val := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h (by simp; scalar_tac), Int.toNat_of_nonneg h]
  have back (y : U64) (h : (y.val : ℤ) < 2 ^ 63) : (UScalar.hcast .I64 y).val = y.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  have quo (y : I64) (h : 0 ≤ y.val) : IScalar.hcast .U64 y / IScalar.hcast .U64 d ⦃ z => (z.val : ℤ) = y.val / d.val ∧ y.val / d.val ≤ y.val ⦄ :=
    spec_mono (U64.div_spec _ (by have := cast d hd.le; omega)) fun z hz =>
      ⟨by rw [hz, Int.natCast_div, cast y h, cast d hd.le], Int.ediv_le_self _ h⟩
  unfold narrow.floor_div
  simp only [lift, bind_tc_ok]
  split
  · refine spec_bind (quo x (by scalar_tac)) fun z ⟨hz, le⟩ => (spec_ok _).2 ?_
    rw [back z (by scalar_tac), hz]
  · refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun y hy => spec_bind (quo y (by scalar_tac)) fun z ⟨hz, le⟩ => ?_
    have b := back z (by scalar_tac)
    have q0 : 0 ≤ y.val / d.val := Int.ediv_nonneg (by scalar_tac) hd.le
    refine spec_mono (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun r hr => ?_
    have e1 := Int.mul_ediv_add_emod y.val d.val
    have e2 := Int.emod_nonneg y.val hd.ne'
    have e3 := Int.emod_lt_of_pos y.val hd
    have hy : y.val = -1 - x.val := hy
    have hr : r.val = -1 - y.val / d.val := by rw [hr, b, hz]; rfl
    rw [hr]
    refine ((Int.ediv_emod_unique (r := d.val - 1 - y.val % d.val) hd).2 ⟨by linarith, by omega, by omega⟩).1.symm
/-- The entry at place to, less the multiple of the entry at place from. -/
theorem less_spec (a b : I64) (t : Slice Entry) (f o : Usize) (hf : f.val < t.val.length) (ho : o.val < t.val.length)
    (h1 : |a.val * re t.val f.val| ≤ 2 ^ 59) (h2 : |b.val * im t.val f.val| ≤ 2 ^ 59) (h3 : |a.val * im t.val f.val| ≤ 2 ^ 59)
    (h4 : |b.val * re t.val f.val| ≤ 2 ^ 59) (h5 : |re t.val o.val| ≤ 2 ^ 50) (h6 : |im t.val o.val| ≤ 2 ^ 50) :
    narrow.less a b t f o ⦃ r => ∃ x : Entry, r.val = t.val.set o.val x ∧
      (x.val[0]!).val = re t.val o.val - (a.val * re t.val f.val - b.val * im t.val f.val) / 2 ^ 30 ∧
      (x.val[1]!).val = im t.val o.val - (a.val * im t.val f.val + b.val * re t.val f.val) / 2 ^ 30 ⦄ := by
  unfold narrow.less
  refine spec_bind (slice_index t f hf) fun x hx => spec_bind (slice_index t o ho) fun v hv => ?_
  unfold re im at *
  rw [← hx] at h1 h2 h3 h4 ⊢; rw [← hv] at h5 h6 ⊢
  simp only [two_eq, bind_tc_ok]
  refine spec_bind (mul64 (by omega)) fun p1 e1 => spec_bind (mul64 (by omega)) fun p2 e2 => ?_
  rw [← e1] at h1 ⊢; rw [← e2] at h2 ⊢
  rw [abs_le] at h1 h2 h5 h6
  refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun s1 f1 => spec_bind (shr s1 _ 30 rfl (by decide)) fun q1 g1 =>
    spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun r1 k1 => ?_
  refine spec_bind (mul64 (by omega)) fun p3 e3 => spec_bind (mul64 (by omega)) fun p4 e4 => ?_
  rw [← e3] at h3 ⊢; rw [← e4] at h4 ⊢
  rw [abs_le] at h3 h4
  refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun s2 f2 => spec_bind (shr s2 _ 30 rfl (by decide)) fun q2 g2 =>
    spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun r2 k2 => ?_
  refine spec_mono (Slice.update_spec _ _ _ ho) fun r hr => ⟨_, (congrArg Slice.val hr).trans (Slice.set_val_eq ..), ?_, ?_⟩
  · show r1.val = _; rw [k1, g1, f1]
  · show r2.val = _; rw [k2, g2, f2]

/-! ## Multiples of a line that passed its tests -/
theorem cross {x y d B : ℤ} (hx : x ^ 2 ≤ d * B) (hy : y ^ 2 ≤ d * B) : |x| * |y| ≤ d * B := by
  nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
theorem factor_le {x y d : ℤ} (hd : 0 < d) (hxy : |x| * |y| ≤ d * 2 ^ 28) (hy : |y| ≤ 2 ^ 28) : |x * 2 ^ 30 / d * y| ≤ 2 ^ 59 := by
  have e1 := Int.mul_ediv_add_emod (x * 2 ^ 30) d
  have e2 := Int.emod_nonneg (x * 2 ^ 30) hd.ne'
  have e3 := Int.emod_lt_of_pos (x * 2 ^ 30) hd
  generalize x * 2 ^ 30 / d = a at *
  have : |a| * d ≤ |x| * 2 ^ 30 + d := by
    rcases abs_cases a with h | h <;> rcases abs_cases x with g | g <;> nlinarith
  rw [abs_mul]
  refine le_of_mul_le_mul_right ?_ hd
  nlinarith [abs_nonneg y, mul_le_mul_of_nonneg_right this (abs_nonneg y), mul_le_mul_of_nonneg_left hy hd.le]
theorem factor_sign {x d : ℤ} (hd : 0 < d) : 0 ≤ x * 2 ^ 30 / d * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg (Int.ediv_nonneg (by positivity) hd.le) h
  · exact mul_nonneg_of_nonpos_of_nonpos (Int.ediv_nonpos_of_nonpos_of_neg (by nlinarith) hd) h
theorem place {k i l : ℕ} (hi : i < k) (hl : l < k) : k * i + l < k * k := by nlinarith
theorem place_inj {k i l i' l' : ℕ} (hl : l < k) (hl' : l' < k) (h : k * i + l = k * i' + l') : i = i' ∧ l = l' := by
  have a := congrArg (· / k) h
  have b := congrArg (· % k) h
  simp only [Nat.mul_add_div (by omega : k > 0), Nat.div_eq_of_lt hl, Nat.div_eq_of_lt hl', Nat.mul_add_mod, Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt hl'] at a b
  exact ⟨a, b⟩
/-- What the tests of pivot p leave on line p. -/
def Passed (k p : ℕ) (t : List Entry) : Prop := 0 < re t (k * p + p) ∧ ∀ i, p < i → i < k → |re t (k * p + i)| ≤ 2 ^ 28 ∧ |im t (k * p + i)| ≤ 2 ^ 28 ∧
  re t (k * p + i) ^ 2 + im t (k * p + i) ^ 2 ≤ re t (k * p + p) * 2 ^ 28
/-- The factors for line i, and the entry (i, l) after the pivot. -/
def fa (k p i : ℕ) (t : List Entry) : ℤ := re t (k * p + i) * 2 ^ 30 / re t (k * p + p)
def fb (k p i : ℕ) (t : List Entry) : ℤ := -im t (k * p + i) * 2 ^ 30 / re t (k * p + p)
def Cleared (k p i l : ℕ) (t r : List Entry) : Prop :=
  re r (k * i + l) = re t (k * i + l) - (fa k p i t * re t (k * p + l) - fb k p i t * im t (k * p + l)) / 2 ^ 30 ∧
  im r (k * i + l) = im t (k * i + l) - (fa k p i t * im t (k * p + l) + fb k p i t * re t (k * p + l)) / 2 ^ 30
theorem Passed.le {k p i l : ℕ} {t : List Entry} (h : Passed k p t) (hi : p < i) (hi' : i < k) (hl : p < l) (hl' : l < k) :
    |fa k p i t * re t (k * p + l)| ≤ 2 ^ 59 ∧ |fb k p i t * im t (k * p + l)| ≤ 2 ^ 59 ∧ |fa k p i t * im t (k * p + l)| ≤ 2 ^ 59 ∧
      |fb k p i t * re t (k * p + l)| ≤ 2 ^ 59 := by
  obtain ⟨-, -, a⟩ := h.2 i hi hi'
  obtain ⟨b1, b2, b⟩ := h.2 l hl hl'
  have a1 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) a
  have a2 := (neg_sq _).trans_le (le_trans (le_add_of_nonneg_left (sq_nonneg _)) a)
  have c1 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) b
  have c2 := le_trans (le_add_of_nonneg_left (sq_nonneg _)) b
  exact ⟨factor_le h.1 (cross a1 c1) b1, factor_le h.1 (cross a2 c2) b2, factor_le h.1 (cross a1 c2) b2, factor_le h.1 (cross a2 c1) b1⟩
theorem at_spec (k i l : Usize) (hk : k.val ≤ 33) (hi : i.val < k.val) (hl : l.val ≤ k.val) {β : Type} {f : Usize → Result β} {post : β → Prop}
    (h : ∀ j : Usize, j.val = k.val * i.val + l.val → f j ⦃ post ⦄) : (do let x ← k * i; let y ← x + l; f y) ⦃ post ⦄ := by
  have : k.val * i.val ≤ 33 * 33 := Nat.mul_le_mul hk (by omega)
  have := usize_big
  exact spec_bind (Usize.mul_spec (by scalar_tac)) fun x hx => spec_bind (Usize.add_spec (by scalar_tac)) fun y hy => h y (by rw [hy, hx])
variable (k : Usize) (hk : k.val ≤ 33) (t : Slice Entry) (hl : t.val.length = k.val * k.val)
include hk hl
theorem clear_spec (p i : Usize) (hp : p.val < i.val) (hi : i.val < k.val) (h : Passed k.val p.val t.val)
    (hb : ∀ l, i.val ≤ l → l < k.val → |re t.val (k.val * i.val + l)| ≤ 2 ^ 50 ∧ |im t.val (k.val * i.val + l)| ≤ 2 ^ 50) :
    narrow.clear k t p i ⦃ r => r.val.length = t.val.length ∧ (∀ l, i.val ≤ l → l < k.val → Cleared k.val p.val i.val l t.val r.val) ∧
      ∀ i' l, l < k.val → ¬ (i' = i.val ∧ i.val ≤ l) → r.val[k.val * i' + l]! = t.val[k.val * i' + l]! ⦄ := by
  unfold narrow.clear
  obtain ⟨b1, b2, -⟩ := h.2 _ hp hi
  refine at_spec k p p hk (by omega) (by omega) fun j hj => spec_bind (slice_index t j (by rw [hj, hl]; exact place (by omega) (by omega)))
    fun a ha => spec_bind (two a).1 fun d hd => at_spec k p i hk (by omega) (by omega) fun j' hj' =>
    spec_bind (slice_index t j' (by rw [hj', hl]; exact place (by omega) hi)) fun e he => spec_bind (two e).1 fun x hx => ?_
  have hd : d.val = re t.val (k.val * p.val + p.val) := by rw [hd, ha, hj, re]
  have hx : x.val = re t.val (k.val * p.val + i.val) := by rw [hx, he, hj', re]
  refine spec_bind (shl x _ 30 rfl (by decide) (by rw [hx]; omega)) fun x' hx' => spec_bind (floor_div_spec x' d (hd ▸ h.1)) fun a1 ha1 =>
    spec_bind (two e).2 fun y hy => ?_
  have hy : y.val = im t.val (k.val * p.val + i.val) := by rw [hy, he, hj', im]
  refine spec_bind (shl y _ 30 rfl (by decide) (by rw [hy]; omega)) fun y' hy' => ?_
  rw [← hy, abs_le] at b2
  step as ⟨z, hz⟩
  refine spec_bind (floor_div_spec z d (hd ▸ h.1)) fun b hb' => ?_
  have ea : a1.val = fa k.val p.val i.val t.val := by rw [ha1, hx', hx, hd, fa]
  have eb : b.val = fb k.val p.val i.val t.val := by rw [hb', hz, hy', hy, hd, fb, neg_mul]
  unfold narrow.clear_loop
  refine index_loop _ (fun c (r : Slice Entry) => i.val ≤ c ∧ r.val.length = t.val.length ∧
    (∀ l, i.val ≤ l → l < c → Cleared k.val p.val i.val l t.val r.val) ∧
    ∀ i' l, l < k.val → ¬ (i' = i.val ∧ i.val ≤ l ∧ l < c) → r.val[k.val * i' + l]! = t.val[k.val * i' + l]!) _ i k t hi.le
    ⟨le_rfl, rfl, fun l a b => by omega, fun _ _ _ _ => rfl⟩ ?_ ?_
  · rintro l it it' r hl' e ⟨h0, len, done, rest⟩
    unfold narrow.clear_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    refine at_spec k p l hk (by omega) hl'.le fun f hf => at_spec k i l hk hi hl'.le fun o ho => ?_
    have r1 := rest p.val l.val hl' (by omega)
    have r2 := rest i.val l.val hl' (by omega)
    have c1 : re r.val f.val = re t.val (k.val * p.val + l.val) := by rw [re, hf, r1, re]
    have c2 : im r.val f.val = im t.val (k.val * p.val + l.val) := by rw [im, hf, r1, im]
    have c3 : re r.val o.val = re t.val (k.val * i.val + l.val) := by rw [re, ho, r2, re]
    have c4 : im r.val o.val = im t.val (k.val * i.val + l.val) := by rw [im, ho, r2, im]
    have ino : o.val < r.val.length := by rw [ho, len, hl]; exact place hi hl'
    obtain ⟨g1, g2, g3, g4⟩ := h.le hp hi (l := l.val) (by omega) hl'
    refine spec_bind (less_spec a1 b r f o (by rw [hf, len, hl]; exact place (by omega) hl') ino (by rwa [ea, c1]) (by rwa [eb, c2])
      (by rwa [ea, c2]) (by rwa [eb, c1]) (c3 ▸ (hb _ h0 hl').1) (c4 ▸ (hb _ h0 hl').2)) ?_
    rintro r' ⟨w, hw, w1, w2⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, by rw [hw, List.length_set, len], fun l' a b => ?_, fun i' l' a b => ?_⟩
    · by_cases c : l' = l.val
      · subst c
        simp only [Cleared, re, im, hw, get_set _ _ _ _ ino, if_pos ho.symm]
        exact ⟨by rw [w1, ea, eb, c1, c2, c3]; rfl, by rw [w2, ea, eb, c1, c2, c4]; rfl⟩
      · have := done l' a (by omega)
        simp only [Cleared, re, im, hw, get_set _ _ _ _ ino, if_neg (show ¬ k.val * i.val + l' = o.val by omega)] at this ⊢
        exact this
    · rw [hw, get_set _ _ _ _ ino, if_neg fun c => by have := place_inj a hl' (c.trans ho); omega]
      exact rest i' l' a (by omega)
  · rintro it it' r e ⟨-, len, done, rest⟩
    unfold narrow.clear_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, done, fun i' l a b => rest i' l a (by omega)⟩
theorem clear_below_spec (p : Usize) (hp : p.val < k.val) (h : Passed k.val p.val t.val)
    (hb : ∀ i l, i ≤ l → l < k.val → |re t.val (k.val * i + l)| ≤ 2 ^ 50 ∧ |im t.val (k.val * i + l)| ≤ 2 ^ 50) :
    narrow.clear_below k t p ⦃ r => r.val.length = t.val.length ∧ (∀ i l, p.val < i → i ≤ l → l < k.val → Cleared k.val p.val i l t.val r.val) ∧
      ∀ i l, l < k.val → ¬ (p.val < i ∧ i ≤ l) → r.val[k.val * i + l]! = t.val[k.val * i + l]! ⦄ := by
  unfold narrow.clear_below narrow.clear_below_loop
  have := usize_big
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun s hs => ?_
  have hs : s.val = p.val + 1 := hs
  refine index_loop _ (fun c (r : Slice Entry) => p.val < c ∧ r.val.length = t.val.length ∧
    (∀ i l, p.val < i → i < c → i ≤ l → l < k.val → Cleared k.val p.val i l t.val r.val) ∧
    ∀ i l, l < k.val → ¬ (p.val < i ∧ i < c ∧ i ≤ l) → r.val[k.val * i + l]! = t.val[k.val * i + l]!) _ s k t (by omega)
    ⟨by omega, rfl, fun i l a b => by omega, fun _ _ _ _ => rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, len, done, rest⟩
    unfold narrow.clear_below_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    have row (i' l : ℕ) (a : l < k.val) (b : i' = p.val ∨ i' = i.val) :
        re r.val (k.val * i' + l) = re t.val (k.val * i' + l) ∧ im r.val (k.val * i' + l) = im t.val (k.val * i' + l) := by
      simp only [re, im, rest i' l a (by omega), and_self]
    have pass : Passed k.val p.val r.val := ⟨(row _ _ hp (.inl rfl)).1 ▸ h.1, fun j a b => by
      rw [(row _ _ hp (.inl rfl)).1, (row _ _ b (.inl rfl)).1, (row _ _ b (.inl rfl)).2]; exact h.2 j a b⟩
    refine spec_bind (clear_spec k hk r (len.trans hl) p i h0 hi pass fun l a b => by
      rw [(row _ _ b (.inr rfl)).1, (row _ _ b (.inr rfl)).2]; exact hb _ _ a b) fun r' ⟨len', done', rest'⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by omega, len'.trans len, fun i' l a b c d => ?_, fun i' l a b => ?_⟩
    · by_cases q : i' = i.val
      · have := done' l (q ▸ c) d
        subst q
        simpa only [Cleared, fa, fb, (row _ _ hp (.inl rfl)).1, row _ _ d (.inl rfl), row _ _ d (.inr rfl), row _ _ hi (.inl rfl)] using this
      · have := done i' l a (by omega) c d
        simpa only [Cleared, re, im, rest' i' l d (by omega)] using this
    · rw [rest' i' l a (by omega), rest i' l a (by omega)]
  · rintro it it' r e ⟨-, len, done, rest⟩
    unfold narrow.clear_below_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, fun i l a b c => done i l a (by omega) b c, fun i l a b => rest i l a (by omega)⟩
omit hk hl in
theorem fits_spec (lam d g : I64) (e : Entry) {L : ℕ} (hL : lam.val = L) (h17 : L < 2 ^ 17) (hd : 0 < d.val) (hd' : d.val ≤ 2 ^ 28) (hg : g.val ≤ 2 ^ 28) :
    narrow.fits lam d e g ⦃ r => r = true ↔ 0 < g.val ∧ |(e.val[0]!).val| ≤ 2 ^ 11 * L ∧ |(e.val[1]!).val| ≤ 2 ^ 11 * L ∧
      (e.val[0]!).val ^ 2 + (e.val[1]!).val ^ 2 ≤ d.val * g.val ⦄ := by
  unfold narrow.fits
  simp only [two_eq, bind_tc_ok]
  generalize e.val[0]! = x
  generalize e.val[1]! = y
  refine spec_bind (shl lam _ 11 rfl (by decide) (by rw [hL, abs_of_nonneg (by omega)]; omega)) fun most hm => ?_
  rw [hL] at hm
  obtain ⟨n, en, hn⟩ : ∃ n : I64, -. most = ok n ∧ n.val = -most.val := by
    refine spec_imp_exists ?_
    step as ⟨z, hz⟩
    exact hz
  simp only [en, bind_tc_ok]
  refine spec_bind (Pₘ := fun s : Bool => s = true ↔ |x.val| ≤ 2 ^ 11 * L ∧ |y.val| ≤ 2 ^ 11 * L) ?_ fun s hs => ?_
  · simp only [abs_le]
    split_ifs <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
  split
  · have g0 : 0 < g.val := by scalar_tac
    split
    · obtain ⟨a, b⟩ := hs.1 ‹_›
      have a2 : x.val * x.val ≤ 2 ^ 56 := by nlinarith [abs_mul_abs_self x.val, abs_nonneg x.val]
      have b2 : y.val * y.val ≤ 2 ^ 56 := by nlinarith [abs_mul_abs_self y.val, abs_nonneg y.val]
      have := mul_self_nonneg x.val; have := mul_self_nonneg y.val
      have c2 : d.val * g.val ≤ 2 ^ 56 := by nlinarith
      have := mul_pos hd g0
      refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun u hu => spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun v hv =>
        spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun w hw => spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun z hz => ?_
      simp only [spec_ok, decide_eq_true_eq, g0, a, b, true_and, pow_two, ← hu, ← hv, ← hw, ← hz]
      scalar_tac
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (hs.2 ⟨h.2.1, h.2.2.1⟩) ‹_›⟩
  · exact (spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
/-- The tests on line i under pivot p. -/
def Fit (L k p i : ℕ) (t : List Entry) : Prop := 0 < re t (k * i + i) ∧ |re t (k * p + i)| ≤ 2 ^ 11 * L ∧ |im t (k * p + i)| ≤ 2 ^ 11 * L ∧
  re t (k * p + i) ^ 2 + im t (k * p + i) ^ 2 ≤ re t (k * p + p) * re t (k * i + i)
theorem sound_spec (lam : I64) {L : ℕ} (hL : lam.val = L) (h17 : L < 2 ^ 17) (p : Usize) (hp : p.val < k.val)
    (hd : ∀ i < k.val, re t.val (k.val * i + i) ≤ 2 ^ 28) : narrow.sound k lam t p
    ⦃ r => r = true ↔ 0 < re t.val (k.val * p.val + p.val) ∧ ∀ i, p.val < i → i < k.val → Fit L k.val p.val i t.val ⦄ := by
  unfold narrow.sound narrow.sound_loop
  have := usize_big
  refine at_spec k p p hk hp hp.le fun j hj => spec_bind (slice_index t j (by rw [hj, hl]; exact place hp hp)) fun a ha =>
    spec_bind (two a).1 fun d ed => spec_bind (Usize.add_spec (by scalar_tac)) fun s hs => ?_
  have ed : d.val = re t.val (k.val * p.val + p.val) := by rw [ed, ha, hj, re]
  have hs : s.val = p.val + 1 := hs
  refine index_loop _ (fun c (r : Bool) => p.val < c ∧ (r = true ↔ 0 < d.val ∧ ∀ i, p.val < i → i < c → Fit L k.val p.val i t.val)) _ s k _
    (by omega) ⟨by omega, by simp only [decide_eq_true_eq]; exact ⟨fun h => ⟨by scalar_tac, fun i a b => by omega⟩, fun h => by scalar_tac⟩⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, h⟩
    unfold narrow.sound_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    split
    · obtain ⟨d0, before⟩ := h.1 ‹_›
      refine at_spec k p i hk hp hi.le fun x hx => spec_bind (slice_index t x (by rw [hx, hl]; exact place hp hi)) fun u hu =>
        at_spec k i i hk hi hi.le fun y hy => spec_bind (slice_index t y (by rw [hy, hl]; exact place hi hi)) fun v hv =>
        spec_bind (two v).1 fun g hg => ?_
      have hg : g.val = re t.val (k.val * i.val + i.val) := by rw [hg, hv, hy, re]
      refine spec_bind (fits_spec lam d g u hL h17 d0 (ed ▸ hd _ hp) (hg ▸ hd _ hi)) fun f hf => (spec_ok _).2 ⟨_, rfl, by omega, hf.trans ?_⟩
      rw [hu, hx, hg, ed]
      refine ⟨fun c => ⟨ed ▸ d0, fun l a b => ?_⟩, fun c => c.2 _ h0 (by omega)⟩
      by_cases q : l = i.val
      exacts [q ▸ c, before l a (by omega)]
    · exact (spec_ok _).2 ⟨_, rfl, by omega, nofun, fun c => absurd (h.2 ⟨c.1, fun l a b => c.2 l a (by omega)⟩) ‹_›⟩
  · rintro it it' r e ⟨-, h⟩
    unfold narrow.sound_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ed ▸ h⟩
omit hl
/-- The list holds the upper half of T after c pivots, less the imaginary parts on the diagonal, which nothing reads. -/
structure Reads (L c : ℕ) {n : ℕ} (t : List Entry) (T : Fin n → Fin n → ℤ × ℤ) : Prop where
  len : t.length = n * n
  eq : ∀ i l : Fin n, i ≤ l → re t (n * i + l) = (T i l).1 ∧ (i < l → im t (n * i + l) = (T i l).2)
  le : ∀ i l, i ≤ l → l < n → |re t (n * i + l)| ≤ 2 ^ 40 + c * 2 ^ 31 ∧ |im t (n * i + l)| ≤ 2 ^ 40 + c * 2 ^ 31
  diag : ∀ i < n, re t (n * i + i) ≤ 2 ^ 11 * L
variable (lam : I64) {L : ℕ} (hL : lam.val = L) (h17 : L < 2 ^ 17) {T : Fin k.val → Fin k.val → ℤ × ℤ}
include hL h17
theorem pivot_spec (p : Usize) (hp : p.val < k.val) {c : ℕ} (hc : c ≤ 33) (h : Reads L c t.val T) : narrow.pivot k lam t p
    ⦃ r => (pivot L T ⟨p.val, hp⟩).elim (r.1 = false) fun T' => r.1 = true ∧ Reads L (c + 1) r.2.val T' ⦄ := by
  unfold narrow.pivot
  have diag (i) (hi : i < k.val) : re t.val (k.val * i + i) ≤ 2 ^ 28 := by have := h.diag i hi; omega
  refine spec_bind (sound_spec k hk t h.len lam hL h17 p hp diag) fun f hf => ?_
  have e (i l : ℕ) (a : i ≤ l) (b : l < k.val) := h.eq ⟨i, by omega⟩ ⟨l, b⟩ a
  have test : f = true ↔ ¬ ((T ⟨p.val, hp⟩ ⟨p.val, hp⟩).1 ≤ 0 ∨ ∃ i, ⟨p.val, hp⟩ < i ∧ ((T i i).1 ≤ 0 ∨ 2 ^ 11 * (L : ℤ) < |(T ⟨p.val, hp⟩ i).1| ∨
      2 ^ 11 * (L : ℤ) < |(T ⟨p.val, hp⟩ i).2| ∨ (T ⟨p.val, hp⟩ ⟨p.val, hp⟩).1 * (T i i).1 < (T ⟨p.val, hp⟩ i).1 ^ 2 + (T ⟨p.val, hp⟩ i).2 ^ 2)) := by
    rw [hf, (e _ _ le_rfl hp).1]
    simp only [not_or, not_exists, not_and, not_le, not_lt]
    refine and_congr_right fun _ => ⟨fun q i a => ?_, fun q i a b => ?_⟩
    · have := q i a i.2
      rwa [Fit, (e _ _ le_rfl hp).1, (e _ _ le_rfl i.2).1, (e _ _ (le_of_lt a) i.2).1, (e _ _ (le_of_lt a) i.2).2 a] at this
    · rw [Fit, (e _ _ le_rfl hp).1, (e _ _ le_rfl b).1, (e _ _ a.le b).1, (e _ _ a.le b).2 a]; exact q ⟨i, b⟩ a
  unfold pivot
  split
  · rename_i fine
    obtain ⟨d0, fit⟩ := hf.1 fine
    have pass : Passed k.val p.val t.val := ⟨d0, fun i a b => by
      obtain ⟨f1, f2, f3, f4⟩ := fit i a b
      exact ⟨by omega, by omega, f4.trans (mul_le_mul_of_nonneg_left (diag i b) d0.le)⟩⟩
    refine spec_bind (clear_below_spec k hk t h.len p hp pass fun i l a b => by have := h.le i l a b; omega) fun r ⟨len, now, rest⟩ => ?_
    dsimp only
    rw [if_neg (test.1 fine)]
    have same (i l) (a : l < k.val) (b : ¬ (p.val < i ∧ i ≤ l)) :
        re r.val (k.val * i + l) = re t.val (k.val * i + l) ∧ im r.val (k.val * i + l) = im t.val (k.val * i + l) := by
      simp only [re, im, rest i l a b, and_self]
    refine (spec_ok _).2 ⟨rfl, len.trans h.len, fun i l a => ?_, fun i l a b => ?_, fun i a => ?_⟩
    · by_cases q : p.val < i.val
      · have q' : p.val < l.val := q.trans_le a
        obtain ⟨c1, c2⟩ := now i l q a l.2
        rw [if_pos ⟨q, a⟩, c1, c2, fa, fb, (e _ _ le_rfl hp).1, (e _ _ q.le i.2).1, (e _ _ q.le i.2).2 q, (e _ _ q'.le l.2).1,
          (e _ _ q'.le l.2).2 q', (h.eq i l a).1]
        exact ⟨by simp only [mul_comm, neg_mul, mul_neg], fun b => by rw [(h.eq i l a).2 b]; simp only [if_pos b, mul_comm, neg_mul, mul_neg]⟩
      · rw [if_neg fun x => q x.1, (same i l l.2 fun x => q x.1).1, (same i l l.2 fun x => q x.1).2]; exact h.eq i l a
    · have := h.le i l a b
      by_cases q : p.val < i
      · obtain ⟨c1, c2⟩ := now i l q a b
        obtain ⟨g1, g2, g3, g4⟩ := pass.le q (by omega) (l := l) (by omega) b
        rw [c1, c2]
        simp only [abs_le] at *
        push_cast
        omega
      · rw [(same i l b fun x => q x.1).1, (same i l b fun x => q x.1).2]; push_cast; omega
    · have := h.diag i a
      by_cases q : p.val < i
      · have s1 := factor_sign (x := re t.val (k.val * p.val + i)) d0
        have s2 := factor_sign (x := -im t.val (k.val * p.val + i)) d0
        rw [mul_neg] at s2
        rw [(now i i q le_rfl a).1, fa, fb]
        omega
      · rwa [(same i i a fun x => q x.1).1]
  · rename_i fine
    dsimp only
    rw [if_pos (by_contra fun x => fine (test.2 x))]
    exact (spec_ok _).2 rfl
theorem pivots_spec (h : Reads L 0 t.val T) : narrow.pivots k lam t ⦃ r => r.1 = ((List.finRange k.val).foldlM (pivot L) T).isSome ⦄ := by
  unfold narrow.pivots narrow.pivots_loop
  have := usize_big
  refine loop.spec_decr_nat (fun s => k.val - s.2.2.val) (fun s => s.2.2.val ≤ k.val ∧
    (((List.finRange k.val).take s.2.2.val).foldlM (pivot L) T).elim (s.2.1 = false) fun T' => s.2.1 = true ∧ Reads L s.2.2.val s.1.val T')
    _ _ _ ?_ (by exact ⟨Nat.zero_le _, And.intro rfl h⟩)
  rintro ⟨t', f, p⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold narrow.pivots_loop.body
  cases e : ((List.finRange k.val).take p.val).foldlM (pivot L) T with
  | none =>
    rw [e] at h2
    obtain rfl : f = false := h2
    refine (spec_ok _).2 ?_
    rw [← List.take_append_drop p.val (List.finRange k.val), List.foldlM_append, e]; rfl
  | some T' =>
    rw [e] at h2
    obtain ⟨rfl, h2⟩ := h2
    rw [if_pos rfl]
    split
    · have hp : p.val < k.val := by scalar_tac
      refine spec_bind (pivot_spec k hk t' lam hL h17 p hp (by omega) h2) fun ⟨f', t''⟩ g => ?_
      refine spec_bind (Usize.add_spec (by scalar_tac)) fun p' hp' => (spec_ok _).2 ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
      have hp' : p'.val = p.val + 1 := hp'
      dsimp only
      rw [hp', List.take_add_one, List.getElem?_eq_getElem (by simpa using hp), List.foldlM_append, e]
      simpa using g
    · refine (spec_ok _).2 ?_
      rw [List.take_of_length_le (by simp; scalar_tac)] at e
      rw [e]; rfl
end Rime.Mldsa87.StampedTie.Narrow
