import Refine.SeedEngine.Proof.CheckBits.Defs
/-! # The product of each lane with its power of x -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open Refine.SeedEngine.Proof.Gaps (read_array get_array shl_shr spread_word size64 gen_pow)

/-- Word q of entry j, as an element of K. -/
def dg (l : List k.K) (j q : ℕ) : K := digits gen ((l[j]!).val[q]!).val
/-- The words q of the first n entries, as one element. -/
def col (l : List k.K) (n q : ℕ) : K := ∑ j ∈ range n, (gen ^ 64) ^ j * dg l j q

theorem read_mut {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_mut_usize i ⦃ x back => x = a.val[i.val]! ∧ back = a.set i ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos], hb⟩
theorem dg_set {N : Usize} (x : Array k.K N) (c t : Usize) (v : U64) (hc : c.val < N.val) (ht : t.val < 4) (j q : ℕ) :
    dg (x.set c (Std.Array.set (x.val[c.val]!) t v)).val j q = if j = c.val ∧ q = t.val then digits gen v.val else dg x.val j q := by
  unfold dg
  rw [get_array _ _ hc]
  by_cases h : j = c.val
  · subst h
    rw [if_pos rfl, get_array _ _ (by simpa using ht)]
    by_cases h' : q = t.val <;> simp [h']
  · rw [if_neg h, if_neg (by omega)]
theorem dg_put {N : Usize} (x : Array k.K N) (c : Usize) (v : k.K) (hc : c.val < N.val) (j q : ℕ) :
    dg (x.set c v).val j q = if j = c.val then digits gen (v.val[q]!).val else dg x.val j q := by
  unfold dg
  rw [get_array _ _ hc]
  split <;> rfl
theorem dg_zero (N : Usize) (j q : ℕ) : dg (Array.repeat N k.K.ZERO).val j q = 0 := by
  have : (Array.repeat N k.K.ZERO).val[j]! = k.K.ZERO ∨ (Array.repeat N k.K.ZERO).val[j]! = default := by
    by_cases h : j < N.val
    · left; rw [getElem!_pos _ _ (by simpa using h)]; simp
    · right; rw [getElem!_neg _ _ (by simpa using h)]
  unfold dg
  rcases this with h | h <;> rw [h]
  · rw [word_zero, digits_zero]
  · have : ((default : k.K).val[q]!).val = 0 := by
      by_cases h : q < 4
      · interval_cases q <;> rfl
      · rw [getElem!_neg _ _ (by simpa using h)]; rfl
    rw [this, digits_zero]

/-! ## The shift by r bits -/
theorem spread_one (s : check.bits.Sums) (r w : Usize) (y : Array k.K 6#usize) (hr : r.val < 64) (hw : w.val < 4) :
    check.bits.Sums.shift_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ s r y w ⦃ s' y' => s' = s ∧ ∀ j, ∀ q < 4, dg y'.val j q =
      if j = w.val then dg y.val j q + digits gen ((((s.turned.val[w.val]!).val[r.val]!).val[q]!).val <<< r.val % 2 ^ 64)
      else if j = w.val + 1 then digits gen ((((s.turned.val[w.val]!).val[r.val]!).val[q]!).val >>> (64 - r.val)) else dg y.val j q ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop0_loop0
  refine index_loop _ (fun n y' => ∀ j, ∀ q < 4, dg y'.val j q = if n ≤ q then dg y.val j q else
      if j = w.val then dg y.val j q + digits gen ((((s.turned.val[w.val]!).val[r.val]!).val[q]!).val <<< r.val % 2 ^ 64)
      else if j = w.val + 1 then digits gen ((((s.turned.val[w.val]!).val[r.val]!).val[q]!).val >>> (64 - r.val)) else dg y.val j q)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e I
    have hi : i.val < 4 := hi
    simp only [check.bits.Sums.shift_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with read_array as ⟨a, ha⟩
    step with read_array
    step with read_array as ⟨a1, ha1⟩
    step with read_array as ⟨k1, hk1⟩
    step with read_array as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step with read_array as ⟨k2, hk2⟩
    step with read_array as ⟨u, hu⟩
    step with read_mut as ⟨k3, back, hk3, hb⟩
    step as ⟨a2, ha2⟩
    step with read_array as ⟨a3, ha3⟩
    step with read_array
    step with read_array as ⟨a4, ha4⟩
    step with read_array as ⟨k4, hk4⟩
    step with read_array as ⟨t', ht'⟩
    step as ⟨t5, ht5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step with read_mut as ⟨k5, back1, hk5, hb1⟩
    step as ⟨t8, ht8⟩
    step as ⟨a5, ha5⟩
    refine ⟨_, rfl, fun j q hq => ?_⟩
    have e8 : t8.val = (((s.turned.val[w.val]!).val[r.val]!).val[i.val]!).val >>> (64 - r.val) := by
      rw [ht8, ht5, ht', hk4, ha4, hi6, ← Nat.shiftRight_add]; congr 1; omega
    rw [hb1, ha5, hk5, dg_set _ _ _ _ (by scalar_tac) hi, hb, ha2, hk3, dg_set _ _ _ _ (by scalar_tac) hi, I j q hq, e8, UScalar.val_xor,
      digits_xor, ht1, size64, ht, hk1, ha1, hu, hk2, hi7]
    have := I w.val i.val hi
    rw [if_pos le_rfl] at this
    rw [show digits gen ((x.val[w.val]!).val[i.val]!).val = dg y.val w.val i.val from this]
    by_cases c : q = i.val
    · subst c
      by_cases c1 : j = w.val
      · subst c1; simp
      · by_cases c2 : j = w.val + 1 <;> simp [c1, c2]
    · rw [if_neg (by omega), if_neg (by omega)]
      exact if_congr (by omega) rfl rfl
  · intro it it' x e I
    simp only [check.bits.Sums.shift_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun j q hq => ?_⟩
    rw [I j q hq, if_neg (by simp; omega)]
theorem spread_all (s : check.bits.Sums) (r : Usize) (hr : r.val < 64) :
    check.bits.Sums.shift_loop0_loop0 ⟨0#usize, 4#usize⟩ s r (Array.repeat 6#usize k.K.ZERO) ⦃ s' y => s' = s ∧ ∀ q < 4, dg y.val 5 q = 0 ∧
      col y.val 5 q = gen ^ r.val * ∑ w ∈ range 4, (gen ^ 64) ^ w * digits gen (((s.turned.val[w]!).val[r.val]!).val[q]!).val ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop0
  refine index_loop _ (fun n z => z.1 = s ∧ ∀ q < 4, (∀ j, n < j → dg z.2.val j q = 0) ∧ col z.2.val (n + 1) q =
      gen ^ r.val * ∑ w ∈ range n, (gen ^ 64) ^ w * digits gen (((s.turned.val[w]!).val[r.val]!).val[q]!).val)
    _ _ _ _ (by simp) ⟨rfl, fun q _ => ⟨fun j _ => ?_, ?_⟩⟩ ?_ ?_
  · dsimp only
    rw [dg_zero]
  · show col (Array.repeat 6#usize k.K.ZERO).val 1 q = _ * ∑ w ∈ range 0, _
    rw [col, sum_range_one, dg_zero, sum_range_zero, mul_zero, mul_zero]
  · rintro i it it' ⟨s', y⟩ hi e ⟨rfl, I⟩
    have hi : i.val < 4 := hi
    dsimp only at I
    simp only [check.bits.Sums.shift_loop0_loop0.body, e, bind_tc_ok]
    step with spread_one as ⟨s1, y1, h1, h2⟩
    refine ⟨_, rfl, h1, fun q hq => ⟨fun j hj => ?_, ?_⟩⟩ <;> dsimp only
    · rw [h2 j q hq, if_neg (by omega), if_neg (by omega), (I q hq).1 j (by omega)]
    · have := (I q hq).2
      rw [col, sum_range_succ] at this
      rw [col, sum_range_succ _ (i.val + 1), sum_range_succ _ i.val, sum_range_succ _ i.val, h2 _ q hq, h2 _ q hq, if_pos rfl, if_neg (by omega), if_pos rfl,
        sum_congr rfl fun j hj => by rw [h2 j q hq, if_neg (by simp at hj; omega), if_neg (by simp at hj; omega)]]
      linear_combination this + (gen ^ 64) ^ i.val *
        shl_shr gen (((s'.turned.val[i.val]!).val[r.val]!).val[q]!).val (k := r.val) (by omega)
  · rintro it it' ⟨s', y⟩ e ⟨rfl, I⟩
    simp only [check.bits.Sums.shift_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun q hq => ⟨(I q hq).1 5 (by simp), (I q hq).2⟩⟩

/-! ## The shifts by words -/
/-- Word q of m is all ones where p holds, and else zero. -/
def Masks (m : k.K) (p : ℕ → Bool) : Prop := ∀ q < 4, Scalar.Mask m.val[q]! (p q = true)
theorem clear_spec {β : Type} {m : k.K} {p} (h : Masks m p) (a : k.K) {f : k.K → Result β} {post : β → Prop}
    (hf : ∀ v : k.K, (∀ q < 4, digits gen (v.val[q]!).val = if p q then 0 else digits gen (a.val[q]!).val) → f v ⦃ post ⦄) :
    (do let u ← check.bits.and a m; let v ← k.K.plus a u; f v) ⦃ post ⦄ := by
  refine spec_bind (and_words a m) fun u hu => spec_bind (plus_words a u) fun v hv => hf v fun q hq => ?_
  rw [hv q hq, hu q hq, UScalar.val_xor, (h q hq).and_right]
  split <;> simp
theorem choose_spec {β : Type} {m : k.K} {p} (h : Masks m p) (a b : k.K) {f : k.K → Result β} {post : β → Prop}
    (hf : ∀ v : k.K, (∀ q < 4, v.val[q]! = if p q then b.val[q]! else a.val[q]!) → f v ⦃ post ⦄) :
    (do let t ← k.K.plus a b; let u ← check.bits.and t m; let v ← k.K.plus a u; f v) ⦃ post ⦄ := by
  refine spec_bind (plus_words a b) fun t ht => spec_bind (and_words t m) fun u hu => spec_bind (plus_words a u) fun v hv =>
    hf v fun q hq => ?_
  rw [hv q hq, hu q hq, ht q hq, (h q hq).swap_left]
theorem move_one {m : k.K} {p} (h : Masks m p) (y : Array k.K 6#usize) (x : Array k.K 8#usize) :
    check.bits.Sums.shift_loop0_loop1 ⟨1#usize, 6#usize⟩ m y x ⦃ r => ∀ j, ∀ q < 4, dg r.val j q =
      if 1 ≤ j ∧ j < 6 then (if p q then dg y.val (j - 1) q else dg y.val j q) else dg x.val j q ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop1
  refine spec_mono (fill_loop _ (fun j v => ∀ q < 4, v.val[q]! = if p q then (y.val[j - 1]!).val[q]! else (y.val[j]!).val[q]!)
    _ _ x (by simp) (by simp) ?_ ?_) fun r hr j q hq => ?_
  · intro i it it' z h1 h6 e _ _
    have h1 : 1 ≤ i.val := h1
    have h6 : i.val < 6 := h6
    simp only [check.bits.Sums.shift_loop0_loop1.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨a', ha'⟩
    step as ⟨i1, hi1⟩
    step with read_array as ⟨b, hb⟩
    rw [ha', ← ha]
    refine choose_spec h a b fun v hv => ?_
    step as ⟨z', hz⟩
    exact ⟨v, fun q hq => by rw [hv q hq, ha, hb, hi1], by rw [hz]⟩
  · intro it it' z e
    simp [check.bits.Sums.shift_loop0_loop1.body, e]
  · split
    · rename_i c
      rw [dg, hr.1 j c.1 c.2 q hq]
      split <;> rfl
    · rw [dg, hr.2 j (by simp; omega), dg]
theorem move_two {m : k.K} {p} (h : Masks m p) (y x : Array k.K 8#usize) :
    check.bits.Sums.shift_loop0_loop2 ⟨2#usize, 8#usize⟩ m y x ⦃ r => ∀ j, ∀ q < 4, dg r.val j q =
      if 2 ≤ j ∧ j < 8 then (if p q then dg y.val (j - 2) q else dg y.val j q) else dg x.val j q ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop2
  refine spec_mono (fill_loop _ (fun j v => ∀ q < 4, v.val[q]! = if p q then (y.val[j - 2]!).val[q]! else (y.val[j]!).val[q]!)
    _ _ x (by simp) (by simp) ?_ ?_) fun r hr j q hq => ?_
  · intro i it it' z h1 h6 e _ _
    have h1 : 2 ≤ i.val := h1
    have h6 : i.val < 8 := h6
    simp only [check.bits.Sums.shift_loop0_loop2.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨a', ha'⟩
    step as ⟨i1, hi1⟩
    step with read_array as ⟨b, hb⟩
    rw [ha', ← ha]
    refine choose_spec h a b fun v hv => ?_
    step as ⟨z', hz⟩
    exact ⟨v, fun q hq => by rw [hv q hq, ha, hb, hi1], by rw [hz]⟩
  · intro it it' z e
    simp [check.bits.Sums.shift_loop0_loop2.body, e]
  · split
    · rename_i c
      rw [dg, hr.1 j c.1 c.2 q hq]
      split <;> rfl
    · rw [dg, hr.2 j (by simp; omega), dg]

/-! ## The reduction -/
theorem lower_one (p : Array k.K 8#usize) (i : Usize) (hi : i.val < 4) :
    check.bits.Sums.shift_loop0_loop3_loop0 ⟨0#usize, 4#usize⟩ p i ⦃ r => ∀ q < 4, col r.val (7 - i.val) q = col p.val (8 - i.val) q ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop3_loop0
  refine index_loop _ (fun n x => ∀ q < 4, (q < n → col x.val (7 - i.val) q = col p.val (8 - i.val) q) ∧
    (n ≤ q → ∀ j, dg x.val j q = dg p.val j q)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro q it it' x hq e I
    have hq : q.val < 4 := hq
    simp only [check.bits.Sums.shift_loop0_loop3_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    step with read_array as ⟨k1, hk1⟩
    step with read_array as ⟨t, ht⟩
    step with spread_word as ⟨t2, h2⟩
    step with spread_word as ⟨t5, h5⟩
    step with spread_word as ⟨t10, h10⟩
    step as ⟨i8, h8⟩
    step with read_array as ⟨k2, hk2⟩
    step with read_array as ⟨u, hu⟩
    step with read_mut as ⟨k3, back, hk3, hb⟩
    step as ⟨a, ha⟩
    step as ⟨s2, g2⟩
    step as ⟨s5, g5⟩
    step as ⟨s10, g10⟩
    step as ⟨i16, h16⟩
    step with read_array as ⟨k4, hk4⟩
    step with read_array as ⟨v, hv⟩
    step with read_mut as ⟨k5, back1, hk5, hb1⟩
    step as ⟨a1, ha1⟩
    have key : ∀ j q', dg (back1 a1).val j q' = dg x.val j q' + (if j = i8.val ∧ q' = q.val then
        digits gen (t ^^^ t2 ^^^ t5 ^^^ t10).val else 0) + if j = i16.val ∧ q' = q.val then digits gen (s2 ^^^ s5 ^^^ s10).val else 0 := by
      intro j q'
      have hv' : digits gen v.val = dg x.val i16.val q.val := by
        have := dg_set x i8 q (u ^^^ (t ^^^ t2 ^^^ t5 ^^^ t10)) (by scalar_tac) hq i16.val q.val
        rw [if_neg (by omega), ← hk3, ← ha, ← hb] at this
        rw [← this, hv, hk4, dg]
      rw [hb1, ha1, hk5, dg_set _ _ _ _ (by scalar_tac) hq, hb, ha, hk3, dg_set _ _ _ _ (by scalar_tac) hq, UScalar.val_xor v,
        UScalar.val_xor u, digits_xor, digits_xor, hv', hu, hk2]
      by_cases c1 : j = i16.val ∧ q' = q.val
      · rw [if_pos c1, if_pos c1, if_neg (by omega), c1.1, c1.2, add_zero]
      · rw [if_neg c1, if_neg c1, add_zero]
        by_cases c2 : j = i8.val ∧ q' = q.val
        · rw [if_pos c2, if_pos c2, c2.1, c2.2, dg]
        · rw [if_neg c2, if_neg c2, add_zero]
    refine ⟨_, rfl, fun q' hq' => ⟨fun c => ?_, fun c j => ?_⟩⟩
    · by_cases c' : q' = q.val
      · subst c'
        have I' := (I _ hq).2 le_rfl
        have et : digits gen t.val = dg p.val (7 - i.val) q.val := by rw [← I', ht, hk1, h1, dg]
        have e2 := shl_shr gen t.val (k := 2) (by norm_num)
        have e5 := shl_shr gen t.val (k := 5) (by norm_num)
        have e10 := shl_shr gen t.val (k := 10) (by norm_num)
        have e256 : (gen ^ 64) ^ 4 = gen ^ 10 + gen ^ 5 + gen ^ 2 + 1 := by rw [← pow_mul, gen_pow]
        rw [show 8 - i.val = 7 - i.val + 1 by omega, col, col, sum_range_succ, ← et]
        simp only [key, I', mul_add, sum_add_distrib, and_true, mul_ite, mul_zero, sum_ite_eq', mem_range]
        rw [if_pos (by omega), if_pos (by omega), show 7 - i.val = i8.val + 4 by omega, show i16.val = i8.val + 1 by omega]
        simp only [UScalar.val_xor, digits_xor, h2, h5, h10, g2, g5, g10]
        show _ + _ * (_ + digits gen (t.val <<< 2 % _) + digits gen (t.val <<< 5 % _) + digits gen (t.val <<< 10 % _)) +
          _ * (digits gen (t.val >>> (64 - 2)) + digits gen (t.val >>> (64 - 5)) + digits gen (t.val >>> (64 - 10))) = _
        rw [pow_add _ i8.val 4, e256]
        linear_combination (gen ^ 64) ^ i8.val * (e2 + e5 + e10)
      · rw [← (I q' hq').1 (by omega), col, col]
        exact sum_congr rfl fun j _ => by rw [key, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [key, if_neg (by omega), if_neg (by omega), add_zero, add_zero, (I q' hq').2 (by omega)]
  · intro it it' x e I
    simp only [check.bits.Sums.shift_loop0_loop3_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun q hq => (I q hq).1 hq⟩
theorem lower_all (p : Array k.K 8#usize) :
    check.bits.Sums.shift_loop0_loop3 ⟨0#usize, 4#usize⟩ p ⦃ r => ∀ q < 4, col r.val 4 q = col p.val 8 q ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop3
  refine index_loop _ (fun n x => ∀ q < 4, col x.val (8 - n) q = col p.val 8 q) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e I
    simp only [check.bits.Sums.shift_loop0_loop3.body, e, bind_tc_ok]
    step with lower_one as ⟨y, hy⟩
    exact ⟨_, rfl, fun q hq => by rw [← I q hq, ← hy q hq, show 8 - (i.val + 1) = 7 - i.val by omega]⟩
  · intro it it' x e I
    simp only [check.bits.Sums.shift_loop0_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem put_spec (s : check.bits.Sums) (r : Usize) (hr : r.val < 64) (p : Array k.K 8#usize) :
    check.bits.Sums.shift_loop0_loop4 ⟨0#usize, 4#usize⟩ s r p ⦃ s' => ∀ w < 4, ∀ j,
      (s'.turned.val[w]!).val[j]! = if j = r.val then p.val[w]! else (s.turned.val[w]!).val[j]! ⦄ := by
  unfold check.bits.Sums.shift_loop0_loop4
  refine index_loop _ (fun n x => ∀ w < 4, ∀ j,
    (x.turned.val[w]!).val[j]! = if w < n ∧ j = r.val then p.val[w]! else (s.turned.val[w]!).val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e I
    have hi : i.val < 4 := hi
    simp only [check.bits.Sums.shift_loop0_loop4.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step with read_mut as ⟨b, back, hb, hk⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, fun w hw j => ?_⟩
    dsimp only
    rw [hk, get_array _ _ (by scalar_tac)]
    split
    · subst w
      rw [hc, get_array _ _ (by scalar_tac), hb, I _ hi, ha]
      by_cases c : j = r.val <;> simp [c]
    · rw [I w hw]
      exact if_congr (by omega) rfl rfl
  · intro it it' x e I
    simp only [check.bits.Sums.shift_loop0_loop4.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun w hw j => ?_⟩
    rw [I w hw]
    exact if_congr (by simp; omega) rfl rfl

theorem mask_max : Scalar.Mask core.num.U64.MAX (true = true) := by rw [Scalar.Mask, if_pos rfl]; rfl
theorem mask_zero : Scalar.Mask 0#u64 (false = true) := by rw [Scalar.Mask, if_neg (by simp)]; rfl
theorem col_moved {y m : List k.K} {q : ℕ} {b : Bool} (h5 : dg y 5 q = 0) (h0 : dg m 0 q = if b then 0 else dg y 0 q)
    (h : ∀ j, 1 ≤ j → j < 6 → dg m j q = if b then dg y (j - 1) q else dg y j q) :
    col m 6 q = (gen ^ 64) ^ b.toNat * col y 5 q := by
  simp only [col, sum_range_succ, sum_range_zero, h0, h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 3 (by omega) (by omega),
    h 4 (by omega) (by omega), h 5 (by omega) (by omega), h5]
  generalize gen ^ 64 = t
  cases b
  · simp
  · simp; ring
theorem col_twice {y m : List k.K} {q : ℕ} {b : Bool} (h6 : dg y 6 q = 0) (h7 : dg y 7 q = 0) (h0 : dg m 0 q = if b then 0 else dg y 0 q)
    (h1 : dg m 1 q = if b then 0 else dg y 1 q) (h : ∀ j, 2 ≤ j → j < 8 → dg m j q = if b then dg y (j - 2) q else dg y j q) :
    col m 8 q = (gen ^ 64) ^ (2 * b.toNat) * col y 6 q := by
  simp only [col, sum_range_succ, sum_range_zero, h0, h1, h 2 (by omega) (by omega), h 3 (by omega) (by omega),
    h 4 (by omega) (by omega), h 5 (by omega) (by omega), h 6 (by omega) (by omega), h 7 (by omega) (by omega), h6, h7]
  generalize gen ^ 64 = t
  cases b
  · simp
  · simp; ring

theorem shift_loop (s : check.bits.Sums) {odd high : k.K} (ho : Masks odd fun q => q % 2 = 1) (hh : Masks high fun q => 2 ≤ q) :
    check.bits.Sums.shift_loop0 ⟨0#usize, 64#usize⟩ s odd high ⦃ r => ∀ l < 256, turnSum r.turned l = gen ^ l * turnSum s.turned l ⦄ := by
  unfold check.bits.Sums.shift_loop0
  refine index_loop _ (fun n x => (∀ l < 256, l % 64 < n → turnSum x.turned l = gen ^ l * turnSum s.turned l) ∧
    ∀ w < 4, ∀ j, n ≤ j → (x.turned.val[w]!).val[j]! = (s.turned.val[w]!).val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨I1, I2⟩
    have hi : i.val < 64 := hi
    simp only [check.bits.Sums.shift_loop0.body, e, bind_tc_ok]
    step as ⟨i', hi'⟩
    step as ⟨r, hr⟩
    have hr : r.val = i.val := by rw [hr, hi']; exact Nat.mod_eq_of_lt hi
    step with spread_all as ⟨x', y, hx, hy⟩
    subst x'
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨a', ha'⟩
    rw [ha', ← ha]
    refine clear_spec ho a fun v hv => ?_
    step as ⟨m0, hm0⟩
    step with move_one ho as ⟨m, hm⟩
    step with read_array as ⟨b, hb⟩
    step with read_array as ⟨b', hb'⟩
    rw [hb', ← hb]
    refine clear_spec hh b fun u hu => ?_
    step as ⟨p0, hp0⟩
    step with read_array as ⟨c, hc⟩
    step with read_array as ⟨c', hc'⟩
    rw [hc', ← hc]
    refine clear_spec hh c fun t ht => ?_
    step as ⟨p1, hp1⟩
    step with move_two hh as ⟨p2, hp2⟩
    step with lower_all as ⟨p3, hp3⟩
    step with put_spec as ⟨z, hz⟩
    refine ⟨_, rfl, fun l hl hl' => ?_, fun w hw j hj => by rw [hz w hw, if_neg (by omega), I2 w hw j (by omega)]⟩
    by_cases cl : l % 64 = i.val
    · have hq : l / 64 < 4 := by omega
      have e1 : turnSum z.turned l = col p3.val 4 (l / 64) :=
        sum_congr rfl fun w hw => by rw [hz w (by simpa using hw), if_pos (by omega), dg]
      have e2 := col_moved (y := y.val) (m := m.val) (b := decide (l / 64 % 2 = 1)) (hy _ hq).1
        (by rw [hm 0 _ hq, if_neg (by omega), hm0, dg_put _ _ _ (by simp), if_pos (by simp), hv _ hq, ha]; rfl)
        fun j h1 h2 => by rw [hm j _ hq, if_pos ⟨h1, h2⟩]
      have z6 : ∀ j, 6 ≤ j → dg m.val j (l / 64) = 0 := fun j hj => by
        rw [hm j _ hq, if_neg (by omega), hm0, dg_put _ _ _ (by simp), if_neg (by simp; omega), dg_zero]
      have e3 := col_twice (y := m.val) (m := p2.val) (b := decide (2 ≤ l / 64)) (z6 6 le_rfl) (z6 7 (by omega))
        (by rw [hp2 0 _ hq, if_neg (by omega), hp1, dg_put _ _ _ (by simp), if_neg (by simp), hp0, dg_put _ _ _ (by simp), if_pos (by simp),
          hu _ hq, hb]; rfl)
        (by rw [hp2 1 _ hq, if_neg (by omega), hp1, dg_put _ _ _ (by simp), if_pos (by simp), ht _ hq, hc]; rfl)
        fun j h1 h2 => by rw [hp2 j _ hq, if_pos ⟨h1, h2⟩]
      have e4 : turnSum s.turned l =
          ∑ w ∈ range 4, (gen ^ 64) ^ w * digits gen (((x.turned.val[w]!).val[r.val]!).val[l / 64]!).val :=
        sum_congr rfl fun w hw => by rw [I2 w (by simpa using hw) r.val (by omega), cl, hr]
      have : 2 * (decide (2 ≤ l / 64)).toNat + (decide (l / 64 % 2 = 1)).toNat = l / 64 := by
        generalize l / 64 = q at hq
        interval_cases q <;> rfl
      rw [e1, hp3 _ hq, e3, e2, (hy _ hq).2, ← e4, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_add, this,
        show 64 * (l / 64) + r.val = l by omega]
    · rw [← I1 l hl (by omega)]
      exact sum_congr rfl fun w hw => by rw [hz w (by simpa using hw), if_neg (by omega)]
  · rintro it it' x e ⟨I1, -⟩
    simp only [check.bits.Sums.shift_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => I1 l hl (Nat.mod_lt _ (by norm_num))⟩

theorem shift_spec (s : check.bits.Sums) :
    check.bits.Sums.shift s ⦃ r => ∀ l < 256, turnSum r.turned l = gen ^ l * turnSum s.turned l ⦄ := by
  unfold check.bits.Sums.shift
  step as ⟨a, ha⟩
  step with read_array as ⟨odd, ho⟩
  step with read_array as ⟨high, hh⟩
  subst a
  refine shift_loop s (fun q hq => ?_) fun q hq => ?_
  · rw [ho]
    interval_cases q
    exacts [mask_zero, mask_max, mask_zero, mask_max]
  · rw [hh]
    interval_cases q
    exacts [mask_zero, mask_zero, mask_max, mask_max]

end Refine.SeedEngine.Batch.Proof.Bits
