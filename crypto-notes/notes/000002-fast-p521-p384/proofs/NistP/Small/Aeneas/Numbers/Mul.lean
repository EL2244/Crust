import NistP.Small.Aeneas.Numbers.Words
/-! # Shifts, and Montgomery's multiplication -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

set_option exponentiation.threshold 600

theorem num_shift {k : ℕ} (hk : k ≤ 64) : ∀ {l z : List U64}, z.length = l.length →
    (∀ j < l.length, (z[j]!).val = (l[j]!).val / 2 ^ k + 2 ^ (64 - k) * ((l[j + 1]?.getD 0#u64).val % 2 ^ k)) → num z = num l / 2 ^ k
  | [], [], _, _ => by simp [num_nil]
  | a :: l, b :: z, e, h => by
    have p : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← pow_add]; congr 1; omega
    have m : (l[0]?.getD 0#u64).val % 2 ^ k = num l % 2 ^ k := by cases l <;> simp [num_nil, num_cons, p, Nat.mul_assoc]
    have := h 0 (by simp)
    simp only [List.getElem!_cons_zero, List.getElem?_cons_succ, m] at this
    rw [num_cons, num_cons, num_shift hk (l := l) (z := z) (by simpa using e) (fun j hj => by simpa using h (j + 1) (by simpa using hj)), this, p, Nat.mul_assoc, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity)]
    linear_combination 2 ^ (64 - k) * Nat.mod_add_div (num l) (2 ^ k)

@[step] theorem shift_right_spec (x : Nine) (k : Usize) (h0 : 0 < k.val) (h : k.val < 64) : curve.shift_right x k ⦃ r => num r.val = num x.val / 2 ^ k.val ⦄ := by
  unfold curve.shift_right curve.shift_right_loop
  apply spec_bind (array_spec _ _ _ _ _ (fun j w => w.val = (x.val[j]!).val / 2 ^ k.val) (by simp [core.default.DefaultU64]) ?_)
  · intro z hz
    apply range_loop (fun i (z : Nine) => ∀ j < 9, (z.val[j]!).val = (x.val[j]!).val / 2 ^ k.val + if j < i then 2 ^ (64 - k.val) * ((x.val[j + 1]?.getD 0#u64).val % 2 ^ k.val) else 0)
      (by simp) (fun j hj => by simpa using hz j hj)
    · intro i r z _ hi e inv
      have hi : i.val < 8 := hi
      simp only [curve.shift_right_loop.body, e, bind_tc_ok]
      step as ⟨i1, h1⟩; step as ⟨u, hu⟩; step as ⟨s, hs⟩; step as ⟨v, hv, _⟩; step as ⟨w, hw⟩; step as ⟨t, ht, _⟩; step as ⟨a, ha⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      by_cases c : j = i.val
      · subst c
        have i0 := inv _ hj
        rw [if_neg (by omega), getElem!_pos z.val _ (by simpa using hj), ← hw, Nat.add_zero] at i0
        have lt : w.val < 2 ^ (64 - k.val) := by
          rw [i0, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 64 - k.val + k.val = 64 by omega]; exact (x.val[i.val]!).hBounds
        have ev : v.val = (u.val % 2 ^ k.val) <<< (64 - k.val) := by
          rw [hv, hs, Nat.shiftLeft_eq, Nat.shiftLeft_eq, show U64.size = 2 ^ k.val * 2 ^ (64 - k.val) by rw [← pow_add, show k.val + (64 - k.val) = 64 by omega]; simp [U64.size, U64.numBits],
            Nat.mul_mod_mul_right]
        rw [ha, Array.set_val_eq, getElem!_pos _ _ (by simpa using hj), List.getElem_set_self, ht, UScalar.val_or, ev, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lt, ← i0,
          if_pos (by omega), ← h1, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, ← hu, Nat.shiftLeft_eq]
        ring
      · rw [show (if j < i.val + 1 then _ else 0) = if j < i.val then _ else 0 by congr 1; simp; omega, ← inv j hj]
        simp [ha, List.getElem?_set_ne (Ne.symm c)]
    · intro r z e inv
      simp only [curve.shift_right_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, num_shift h.le (by simp) fun j hj => ?_⟩
      have hj : j < 9 := by simpa using hj
      rw [inv j hj]
      split
      · rfl
      · rw [List.getElem?_eq_none (by simp at *; omega)]; simp
  · intro j hj
    simp only [curve.shift_right.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step as ⟨u, hu⟩; step as ⟨v, hv, _⟩
    rw [hv, hu, Nat.shiftRight_eq_div_pow, getElem!_pos]

@[step] theorem mul_add_spec (x y a c : U64) : modulus.mul_add x y a c ⦃ r d => r.val + 2 ^ 64 * d.val = x.val * y.val + a.val + c.val ⦄ := by
  unfold modulus.mul_add
  have := x.hBounds; have := y.hBounds; have := a.hBounds; have := c.hBounds
  simp only [UScalarTy.numBits] at *
  have : x.val * y.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have up (z : U64) : (UScalar.cast .U128 z).val = z.val := by simp
  step as ⟨i, hi⟩; step as ⟨j, hj⟩; subst hi hj; step as ⟨p, hp⟩; step as ⟨k, hk⟩; subst hk; step as ⟨q, hq⟩; step as ⟨l, hl⟩; subst hl; step as ⟨t, ht⟩
  step as ⟨u, hu, _⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
  simp only [up] at *
  rw [hv, hw, UScalar.cast_val_eq, UScalar.cast_val_eq, hu, Nat.shiftRight_eq_div_pow]
  simp only [UScalarTy.numBits]; omega

abbrev Ten := Std.Array U64 10#usize

theorem drop_succ {l k : List U64} {i} (h : l.drop i = k.drop i) : l.drop (i + 1) = k.drop (i + 1) := by rw [← List.drop_drop, ← List.drop_drop, h]
theorem drop_get {l k : List U64} {i j} (h : l.drop i = k.drop i) (ij : i ≤ j) (a : j < l.length) (b : j < k.length) : l[j] = k[j] := by
  have := congrArg (·[j - i]?) h
  simpa [Nat.add_sub_cancel' ij, a, b] using this

@[step] theorem row_spec (size : Usize) (x y : Nine) (t : Ten) (i : Usize) (h : size.val ≤ 9) (hi : i.val < 9) :
    modulus.mul_loop0_loop0 ⟨0#usize, size⟩ x y t i 0#u64 ⦃ u c => u.val.drop size.val = t.val.drop size.val ∧
      num (u.val.take size.val) + 2 ^ (64 * size.val) * c.val = num (x.val.take size.val) * (y.val[i.val]!).val + num (t.val.take size.val) ⦄ := by
  unfold modulus.mul_loop0_loop0
  apply range_loop (fun j (s : Ten × U64) => s.1.val.drop j = t.val.drop j ∧
    num (s.1.val.take j) + 2 ^ (64 * j) * s.2.val = num (x.val.take j) * (y.val[i.val]!).val + num (t.val.take j)) (by simp) (by simp [num_nil])
  · rintro j r ⟨u, c⟩ _ hj e ⟨i1, i2⟩
    simp only [modulus.mul_loop0_loop0.body, e, bind_tc_ok] at *
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨d, hd⟩; step as ⟨v, c', hv⟩; step as ⟨u', hu⟩
    refine ⟨_, rfl, by rw [hu, Array.set_val_eq, List.drop_set_of_lt (by omega), drop_succ i1], ?_⟩
    rw [drop_get i1 le_rfl _ (by simp; omega)] at hd
    rw [hu, Array.set_val_eq, num_set_take _ (by simp; omega), num_take_succ _ (by simp; omega), num_take_succ _ (by simp; omega), ← ha, ← hd, Nat.mul_succ, pow_add]
    rw [getElem!_pos _ _ (by simpa using hi), ← hb] at i2 ⊢
    linear_combination i2 + 2 ^ (64 * j.val) * hv
  · rintro r ⟨u, c⟩ e inv
    simpa [modulus.mul_loop0_loop0.body, e] using inv

theorem fold_spec (size : Usize) (m : Slice U64) (t : Ten) (c q : U64) (h0 : 0 < size.val) (h : size.val ≤ 9) (hm : 10 ≤ m.length) (low : ℕ)
    (first : low + 2 ^ 64 * c.val = num (m.val.take 1) * q.val + num (t.val.take 1)) :
    modulus.mul_loop0_loop1 ⟨1#usize, size⟩ m t c q ⦃ u c => u.val.drop size.val = t.val.drop size.val ∧
      low + 2 ^ 64 * num (u.val.take (size.val - 1)) + 2 ^ (64 * size.val) * c.val = num (m.val.take size.val) * q.val + num (t.val.take size.val) ⦄ := by
  unfold modulus.mul_loop0_loop1
  apply range_loop (fun j (s : Ten × U64) => s.1.val.drop j = t.val.drop j ∧
    low + 2 ^ 64 * num (s.1.val.take (j - 1)) + 2 ^ (64 * j) * s.2.val = num (m.val.take j) * q.val + num (t.val.take j)) (by exact h0) (by simpa [num_nil] using first)
  · rintro j r ⟨u, c⟩ j1 hj e ⟨i1, i2⟩
    have j1 : 1 ≤ j.val := j1
    simp only [modulus.mul_loop0_loop1.body, e, bind_tc_ok] at *
    step as ⟨a, ha⟩; step as ⟨d, hd⟩; step as ⟨v, c', hv⟩; step as ⟨k, hk⟩; step as ⟨u', hu⟩
    refine ⟨_, rfl, by rw [hu, Array.set_val_eq, List.drop_set_of_lt (by omega), drop_succ i1], ?_⟩
    rw [drop_get i1 le_rfl _ (by simp; omega)] at hd
    rw [hu, Array.set_val_eq, show j.val + 1 - 1 = k.val + 1 by omega, num_set_take _ (by simp; omega), num_take_succ _ (by scalar_tac), num_take_succ _ (by simp; omega), ← ha, ← hd,
      Nat.mul_succ, pow_add]
    rw [← hk, show j.val = k.val + 1 by omega, Nat.mul_succ, pow_add] at i2
    rw [show j.val = k.val + 1 by omega, Nat.mul_succ, pow_add]
    linear_combination i2 + 2 ^ (64 * k.val) * 2 ^ 64 * hv
  · rintro r ⟨u, c⟩ e inv
    simpa [modulus.mul_loop0_loop1.body, e] using inv

theorem num_take_of_lt {l : List U64} {k} (h : num l < 2 ^ (64 * k)) : num (l.take k) = num l := by
  rcases le_total l.length k with c | c
  · rw [List.take_of_length_le c]
  · have e := num_append (l.take k) (l.drop k)
    rw [List.take_append_drop, List.length_take, min_eq_left c] at e
    rcases Nat.eq_zero_or_pos (num (l.drop k)) with z | z
    · simp [e, z]
    · nlinarith

/-- Ends for all words; Montgomery's product for x, y < m. -/
@[step] theorem mul_spec (x y : Nine) (s : Slice U64) (size : Usize) (hs : 10 ≤ s.length) (h0 : 0 < size.val) (h : size.val ≤ 9) :
    modulus.mul x y s size ⦃ r => ∀ m, num (s.val.take 9) = m → m < 2 ^ (64 * size.val) → m < 2 ^ 575 → ((s.val[9]!).val * m + 1) % 2 ^ 64 = 0 → num x.val < m → num y.val < m →
      num r.val < m ∧ num r.val * 2 ^ (64 * size.val) ≡ num x.val * num y.val [MOD m] ⦄ := by
  unfold modulus.mul modulus.mul_loop0
  set m := num (s.val.take 9) with hm
  have hs' : 10 ≤ s.val.length := hs
  apply spec_bind (range_loop (post := fun t : Ten => m < 2 ^ (64 * size.val) → ((s.val[9]!).val * m + 1) % 2 ^ 64 = 0 → num x.val < m →
      num t.val < 2 * m ∧ num t.val * 2 ^ (64 * size.val) ≡ num x.val * num (y.val.take size.val) [MOD m])
    (fun i (t : Ten) => num (t.val.drop (size.val + 1)) = 0 ∧ (m < 2 ^ (64 * size.val) → ((s.val[9]!).val * m + 1) % 2 ^ 64 = 0 → num x.val < m →
      num (t.val.take (size.val + 1)) < 2 * m ∧ num (t.val.take (size.val + 1)) * 2 ^ (64 * i) ≡ num x.val * num (y.val.take i) [MOD m])) (by simp) ?_ ?_ ?_)
  · intro t ht
    step as ⟨u, hu⟩; step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨r, hr⟩
    rename_i e m1 m2 m3 hx hy; subst e
    obtain ⟨t1, t2⟩ := ht m1 m3 hx
    rw [num_take_of_lt (hy.trans m1)] at t2
    have ea : num a.val = num t.val := by rw [ha, hu, List.drop_zero, Array.val_to_slice]; exact num_take_of_lt (k := 9) (by omega)
    have eb : num b.val = m := by rw [hb]; rfl
    rw [hr, ea, eb]
    split
    · exact ⟨‹_›, t2⟩
    · refine ⟨by omega, .trans (.mul_right _ ?_) t2⟩
      conv_rhs => rw [show num t.val = num t.val - m + m by omega]
      exact (Nat.add_modEq_right).symm
  · have z (l : List U64) (h : ∀ w ∈ l, w ∈ List.replicate 10 0#u64) : num l = 0 := (num_zero l).2 fun w hw => List.eq_of_mem_replicate (h w hw)
    refine ⟨z _ fun _ => List.mem_of_mem_drop, fun _ _ _ => ?_⟩
    rw [z (List.take _ (Array.repeat 10#usize 0#u64).val) fun _ h => by simpa using List.mem_of_mem_take h]
    exact ⟨by omega, by simp [num_nil, Nat.ModEq]⟩
  · intro i r t _ hi e ⟨top, inv⟩
    simp only [modulus.mul_loop0.body, e, bind_tc_ok]
    step as ⟨t1, c, d1, r1⟩; step as ⟨ts, hts⟩; step as ⟨high, ov, o1, o2⟩; step as ⟨t0, ht0⟩; step as ⟨w, hw⟩; step as ⟨q, hq⟩; step as ⟨m0, hm0⟩; step as ⟨low, c1, hl⟩
    step with fold_spec (low := low.val) as ⟨t2, c2, d2, r2⟩
    · rw [num_take_succ _ (by omega), num_take_succ _ (by simp), ← hm0, ← ht0]; simpa [num_nil] using hl
    step as ⟨v, carry, k1, k2⟩; step as ⟨i6, h6⟩; step as ⟨t3, h3⟩; step as ⟨i7, h7⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_, fun m1 m3 hx => ?_⟩
    · rw [ha, h3, Array.set_val_eq, Array.set_val_eq, List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega), drop_succ d2, drop_succ d1, top]
    obtain ⟨b1, b2⟩ := inv m1 m3 hx
    have em : num (s.val.take size.val) = m := by rw [hm, ← num_take_of_lt m1, List.take_take, min_eq_left h]
    have e0 : m % 2 ^ 64 = m0.val := by
      have := m0.hBounds
      rw [hm, ← List.drop_zero (l := s.val.take 9), ← List.getElem_cons_drop (show 0 < (s.val.take 9).length by simp; omega), num_cons, List.getElem_take, ← hm0]
      simp only [UScalarTy.numBits] at this; omega
    have l0 : low.val = 0 := by
      have := low.hBounds
      rw [getElem!_pos _ _ (by omega), ← hw] at m3
      have : low.val ≡ t0.val * (w.val * m + 1) [MOD 2 ^ 64] := by
        have a : low.val ≡ m0.val * q.val + t0.val [MOD 2 ^ 64] := by simp only [Nat.ModEq]; simp at hl; omega
        have b : q.val ≡ t0.val * w.val [MOD 2 ^ 64] := by rw [hq]; simp [Nat.ModEq, U64.size, U64.numBits]
        refine a.trans ((((e0 ▸ Nat.mod_modEq m _).mul b).add_right _).trans (by rw [show m * (t0.val * w.val) + t0.val = t0.val * (w.val * m + 1) by ring]))
      simp only [Nat.ModEq, Nat.mul_mod t0.val, m3, UScalarTy.numBits] at *; omega
    rw [drop_get d1 le_rfl _ (by simp; omega)] at hts
    rw [num_take_succ _ (by simp; omega), ← hts] at b1 b2
    rw [num_take_of_lt (hx.trans m1)] at r1
    have yi : i.val < y.val.length := by simp; omega
    rw [getElem!_pos y.val _ yi] at r1
    have key : num (a.val.take (size.val + 1)) * 2 ^ 64 = num (t.val.take size.val) + 2 ^ (64 * size.val) * ts.val + num x.val * (y.val[i.val]).val + m * q.val := by
      have s1 : size.val = i6.val + 1 := by omega
      have f : num (t3.val.take size.val) = num (t2.val.take i6.val) + 2 ^ (64 * i6.val) * v.val := by rw [h3, Array.set_val_eq, s1, num_set_take _ (by simp; omega)]
      have p : 2 ^ (64 * size.val) = 2 ^ (64 * i6.val) * 2 ^ 64 := by rw [s1, Nat.mul_succ, pow_add]
      rw [ha, Array.set_val_eq, num_set_take _ (by simp; omega), f, h7, p]
      rw [em, l0, ← h6, p] at r2
      rw [p] at r1
      linear_combination r2 + r1 + 2 ^ (64 * i6.val) * 2 ^ 64 * (k2 + o2)
    have := q.hBounds; have := (y.val[i.val]).hBounds
    simp only [UScalarTy.numBits] at *
    refine ⟨by nlinarith, ?_⟩
    rw [num_take_succ _ yi, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _) (2 ^ 64), ← Nat.mul_assoc, key, Nat.add_mul, Nat.add_mul, Nat.mul_assoc m, Nat.mul_add]
    exact (show _ + m * _ ≡ _ [MOD m] from Nat.add_mul_mod_self_left ..).trans (b2.add (by rw [show num x.val * (2 ^ (64 * i.val) * (y.val[i.val]).val) = num x.val * (y.val[i.val]).val * 2 ^ (64 * i.val) by ring]))
  · intro r t e ⟨top, inv⟩
    simp only [modulus.mul_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [← List.take_append_drop (size.val + 1) t.val, num_append, top, Nat.mul_zero, Nat.add_zero]

end NistP.Small.Aeneas
