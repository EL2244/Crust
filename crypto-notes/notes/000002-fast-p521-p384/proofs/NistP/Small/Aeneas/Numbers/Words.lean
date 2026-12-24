import NistP.Small.Aeneas.Numbers.Arrays
import NistP.Small.Words.Numbers
/-! # Numbers in words -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

set_option exponentiation.threshold 600

theorem num_nil : num [] = 0 := rfl
theorem num_cons (a : U64) (l) : num (a :: l) = a.val + 2 ^ 64 * num l := rfl
theorem num_append (a b : List U64) : num (a ++ b) = num a + 2 ^ (64 * a.length) * num b := by
  induction a with
  | nil => simp [num_nil]
  | cons x a ih => rw [List.cons_append, num_cons, num_cons, ih, List.length_cons]; ring
theorem num_lt (l : List U64) : num l < 2 ^ (64 * l.length) := by simpa [num, wl] using number_lt (wl l)
theorem num_nine (x : Nine) : num x.val < 2 ^ 576 := by simpa using num_lt x.val
theorem num_take_succ (l : List U64) {i} (h : i < l.length) : num (l.take (i + 1)) = num (l.take i) + 2 ^ (64 * i) * (l[i]).val := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, num_append, List.length_take, min_eq_left h.le]; simp [num_cons, num_nil]
theorem num_set_take (l : List U64) {i} (h : i < l.length) (v : U64) : num ((l.set i v).take (i + 1)) = num (l.take i) + 2 ^ (64 * i) * v.val := by
  rw [num_take_succ _ (by simpa), List.take_set_of_le le_rfl, List.getElem_set_self]
theorem num_zero (l : List U64) : num l = 0 ↔ ∀ w ∈ l, w = 0#u64 := by
  induction l with
  | nil => simp [num_nil]
  | cons a l ih => rw [num_cons, List.forall_mem_cons, ← ih, UScalar.eq_equiv]; simp
theorem num_inj : ∀ {a b : List U64}, a.length = b.length → num a = num b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, e => by
    have := x.hBounds; have := y.hBounds
    simp only [num_cons, UScalarTy.numBits] at *
    rw [UScalar.eq_of_val_eq (show x.val = y.val by omega), num_inj (a := a) (b := b) (by simpa using l) (by omega)]

theorem val_mk (n : ℕ) : (⟨.ofNat 64 n⟩ : U64).val = n % 2 ^ 64 := (BitVec.toNat_ofNat n 64).trans (by simp only)

@[step] theorem adc_spec (x y c : U64) (h : c.val ≤ 1) : arch.adc x y c ⦃ r d => d.val ≤ 1 ∧ r.val + 2 ^ 64 * d.val = x.val + y.val + c.val ⦄ := by
  have := x.hBounds; have := y.hBounds
  simp only [arch.adc, h, if_true, spec_ok, uncurry'_pair, val_mk]; simp only [UScalarTy.numBits] at *; omega
@[step] theorem sbb_spec (x y c : U64) (h : c.val ≤ 1) : arch.sbb x y c ⦃ r d => d.val ≤ 1 ∧ r.val + y.val + c.val = x.val + 2 ^ 64 * d.val ⦄ := by
  have := x.hBounds; have := y.hBounds
  simp only [arch.sbb, h, if_true, spec_ok, uncurry'_pair, val_mk]; simp only [UScalarTy.numBits] at *; split <;> omega
@[step] theorem opaque_spec (x : U64) : arch.opaque x ⦃ r => r = x ⦄ := by simp [arch.opaque]
@[step] theorem neg_spec (x : U64) : core.num.U64.wrapping_neg x ⦃ r => r.val = (2 ^ 64 - x.val) % 2 ^ 64 ∧ r.bv = -x.bv ⦄ := by
  simp [core.num.U64.wrapping_neg, U64.size, U64.numBits]

theorem beNat_snoc (l : Bytes) (x : UInt8) : beNat (l ++ [x]) = beNat l * 256 + x.toNat := by simp [beNat]

@[step] theorem word_spec (b : Slice U8) (h : b.length ≤ 8) : modulus.word b ⦃ r => r.val = beNat (bl b.val) ⦄ := by
  unfold modulus.word modulus.word_loop
  apply range_loop (fun i (w : U64) => w.val = beNat (bl (b.val.take i))) (by simp) (by simp [bl, beNat])
  · intro i r w _ hi e inv
    simp only [modulus.word_loop.body, e, bind_tc_ok]
    have hi : i.val < b.val.length := by scalar_tac
    have lt : w.val < 2 ^ 56 := inv ▸ (beNat_lt _).trans_le (by
      rw [show 2 ^ 56 = 256 ^ 7 by norm_num]; exact Nat.pow_le_pow_right (by decide) (by simp [bl]; scalar_tac))
    step as ⟨u, hu⟩; step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    have := x.hBounds
    rw [List.take_add_one, List.getElem?_eq_getElem hi, ← hx, bl, List.map_append, Option.toList_some, List.map_singleton, beNat_snoc, ← bl, ← inv, hz, UScalar.val_or,
      hu, hy, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits, Nat.shiftLeft_eq]; omega), UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac),
      ← Nat.shiftLeft_add_eq_or_of_lt (by scalar_tac), Nat.shiftLeft_eq]
    rfl
  · intro r w e inv
    simpa [modulus.word_loop.body, e] using inv

@[step] theorem from_bytes_spec (b : Slice U8) (h : b.length ≤ 72) : modulus.from_bytes b ⦃ r => num r.val = beNat (bl b.val) ⦄ := by
  unfold modulus.from_bytes modulus.from_bytes_loop
  step as ⟨n, hn⟩
  have hn : n.val = (b.val.length + 7) / 8 := by scalar_tac
  have h : b.val.length ≤ 72 := h
  apply range_loop (fun i (w : Nine) => num (w.val.take i) = beNat (bl (b.val.drop (b.val.length - 8 * i))) ∧ ∀ j, i ≤ j → j < 9 → w.val[j]! = 0#u64) (by simp)
    ⟨by simp [num_nil, bl, beNat], fun j _ hj => by rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]⟩
  · intro i r w _ hi e ⟨inv, z⟩
    simp only [modulus.from_bytes_loop.body, e, bind_tc_ok]
    step as ⟨i2, h2⟩; step as ⟨en, he⟩
    simp only [lift, bind_tc_ok]
    generalize h3 : core.num.Usize.saturating_sub en 8#usize = i3
    have he : en.val = b.val.length - 8 * i.val := by scalar_tac
    have h3 : i3.val = en.val - 8 := by
      rw [← h3]; show (BitVec.ofNat _ _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := en.hBounds; simp at this ⊢; omega)]; simp
    have : i3.val ≤ en.val ∧ en.val ≤ b.length := by scalar_tac
    step as ⟨s, hs, ls⟩
    have : s.length ≤ 8 := by rw [ls]; show en.val - i3.val ≤ 8; omega
    step as ⟨x, hx⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_, fun j h1 h2 => ?_⟩
    · have : b.val.drop (b.val.length - 8 * (i.val + 1)) = s.val ++ b.val.drop (b.val.length - 8 * i.val) := by
        rw [hs, List.slice, ← he, show b.val.length - 8 * (i.val + 1) = i3.val by omega]
        conv_lhs => rw [← List.take_append_drop (en.val - i3.val) (b.val.drop i3.val), List.drop_drop, show i3.val + (en.val - i3.val) = en.val by omega]
      rw [ha, Array.set_val_eq, num_set_take _ (by simp; omega), inv, this, hx]
      simp only [bl, List.map_append, beNat_append, List.length_map, List.length_drop]
      rw [show b.val.length - (b.val.length - 8 * i.val) = 8 * i.val by omega, show 256 = 2 ^ 8 from rfl, ← pow_mul]; ring_nf
    · simpa [ha, List.getElem?_set_ne (show i.val ≠ j by omega)] using z j (by omega) h2
  · intro r w e ⟨inv, z⟩
    simp only [modulus.from_bytes_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [show b.val.length - 8 * n.val = 0 by omega, List.drop_zero] at inv
    rw [← inv, ← List.take_append_drop n.val w.val, num_append, (num_zero (w.val.drop _)).2, List.take_append_drop]; · simp
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp at hj
    simpa [getElem!_pos, show n.val + j < 9 by omega] using z (n.val + j) (by omega) (by omega)

@[step] theorem adds_spec (N : Usize) (x y : Slice U64) (c : U64) (hx : N.val ≤ x.length) (hy : N.val ≤ y.length) (hc : c.val ≤ 1) :
    modulus.adds N x y c ⦃ r => r.2.val ≤ 1 ∧ num r.1.val + 2 ^ (64 * N.val) * r.2.val = num (x.val.take N.val) + num (y.val.take N.val) + c.val ⦄ := by
  unfold modulus.adds modulus.adds_loop
  apply range_loop (fun i (s : U64 × Std.Array U64 N) => s.1.val ≤ 1 ∧ num (s.2.val.take i) + 2 ^ (64 * i) * s.1.val = num (x.val.take i) + num (y.val.take i) + c.val)
    (by simp) (by simp [num_nil, hc])
  · rintro i r ⟨d, z⟩ _ hi e ⟨i1, i2⟩
    simp only [modulus.adds_loop.body, e, bind_tc_ok] at *
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨t, d', h1, h2⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, h1, ?_⟩
    rw [ha, Array.set_val_eq, num_set_take _ (by simpa), num_take_succ _ (by scalar_tac), num_take_succ _ (by scalar_tac), ← hu, ← hv, Nat.mul_succ, pow_add]
    linear_combination i2 + 2 ^ (64 * i.val) * h2
  · rintro r ⟨d, z⟩ e inv
    simpa [modulus.adds_loop.body, e, List.take_of_length_le] using inv

@[step] theorem subs_spec (N : Usize) (x y : Slice U64) (c : U64) (hx : N.val ≤ x.length) (hy : N.val ≤ y.length) (hc : c.val ≤ 1) :
    modulus.subs N x y c ⦃ r => r.2.val ≤ 1 ∧ num r.1.val + num (y.val.take N.val) + c.val = num (x.val.take N.val) + 2 ^ (64 * N.val) * r.2.val ⦄ := by
  unfold modulus.subs modulus.subs_loop
  apply range_loop (fun i (s : U64 × Std.Array U64 N) => s.1.val ≤ 1 ∧ num (s.2.val.take i) + num (y.val.take i) + c.val = num (x.val.take i) + 2 ^ (64 * i) * s.1.val)
    (by simp) (by simp [num_nil, hc])
  · rintro i r ⟨d, z⟩ _ hi e ⟨i1, i2⟩
    simp only [modulus.subs_loop.body, e, bind_tc_ok] at *
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨t, d', h1, h2⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, h1, ?_⟩
    rw [ha, Array.set_val_eq, num_set_take _ (by simpa), num_take_succ _ (by scalar_tac), num_take_succ _ (by scalar_tac), ← hu, ← hv, Nat.mul_succ, pow_add]
    linear_combination i2 + 2 ^ (64 * i.val) * h2
  · rintro r ⟨d, z⟩ e inv
    simpa [modulus.subs_loop.body, e, List.take_of_length_le] using inv

@[step] theorem add_spec (x y : Nine) : modulus.add x y ⦃ r => num r.val = (num x.val + num y.val) % 2 ^ 576 ⦄ := by
  unfold modulus.add
  step as ⟨s, hs⟩; step as ⟨t, ht⟩; step as ⟨a, c, h1, h2⟩
  have := num_nine a
  simp [hs, ht, List.take_of_length_le] at h2
  omega

@[step] theorem sub_spec (x y : Nine) : modulus.sub x y ⦃ r => r.2.val = (if num x.val < num y.val then 1 else 0) ∧ num r.1.val + num y.val = num x.val + 2 ^ 576 * r.2.val ⦄ := by
  unfold modulus.sub
  step as ⟨s, hs⟩; step as ⟨t, ht⟩; step as ⟨r, h1, h2⟩
  have := num_nine r.1
  simp [hs, ht, List.take_of_length_le] at h1 h2 ⊢
  split <;> omega

@[step] theorem differs_spec (x : Slice U64) (veil : U64) : modulus.differs x veil ⦃ r => r.val = 0 ↔ ∀ w ∈ x.val, w = veil ⦄ := by
  unfold modulus.differs modulus.differs_loop
  apply range_loop (fun i (o : U64) => o.val = 0 ↔ ∀ w ∈ x.val.take i, w = veil) (by simp) (by simp)
  · intro i r o _ hi e inv
    simp only [modulus.differs_loop.body, e, bind_tc_ok]
    have hi : i.val < x.val.length := by scalar_tac
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi, ← hu, List.forall_mem_append, ← inv, ht, UScalar.val_or, Nat.or_eq_zero_iff, hv, UScalar.val_xor, Nat.xor_eq_zero_iff, ← UScalar.eq_equiv]
    simp
  · intro r o e inv
    simpa [modulus.differs_loop.body, e] using inv

@[step] theorem is_zero_spec (x : Nine) : curve.is_zero x ⦃ r => r = decide (num x.val = 0) ⦄ := by
  unfold curve.is_zero
  step as ⟨s, hs⟩; step as ⟨o, ho⟩
  simp [num_zero, UScalar.eq_equiv, ho, hs]

@[step] theorem in_range_spec (x m : Nine) : modulus.in_range x m ⦃ r => r.val = if 0 < num x.val ∧ num x.val < num m.val then 1 else 0 ⦄ := by
  unfold modulus.in_range
  step as ⟨s, hs⟩; step as ⟨o, ho⟩; step as ⟨t, c, hc, _⟩; step as ⟨n, hn, _⟩; step as ⟨u, hu⟩; rw [UScalar.val_or] at hu; step as ⟨v, hv⟩
  have z : o.val = 0 ↔ num x.val = 0 := by simp [num_zero, ho, hs]
  have := o.hBounds; have := u.hBounds
  have l1 : o.val ≤ u.val := hu ▸ Nat.left_le_or
  have l2 : n.val ≤ u.val := hu ▸ Nat.right_le_or
  have e : v.val = if 0 < num x.val then 1 else 0 := by
    rw [hv, Nat.shiftRight_eq_div_pow]
    simp only [UScalarTy.numBits] at *
    split
    · omega
    · simp [hu, hn, z.2 (by omega)]
  rw [UScalar.val_and, hc, e]
  by_cases a : 0 < num x.val <;> by_cases b : num x.val < num m.val <;> simp [a, b]

theorem xor_keep (a b : BitVec 64) : a ^^^ (a ^^^ b) &&& .allOnes 64 = b := by
  rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

@[step] theorem reduce_spec (x m : Nine) : modulus.reduce x m ⦃ r => num r.val = if num x.val < num m.val then num x.val else num x.val - num m.val ⦄ := by
  unfold modulus.reduce
  step as ⟨t, c, hc, ht⟩; step as ⟨n, hn, _⟩; step as ⟨k, hk⟩; subst hk
  apply spec_mono (array_spec _ _ _ _ _ (fun j w => w = (if num x.val < num m.val then x else t).val[j]!) (by simp [core.default.DefaultU64]) ?_)
  · intro r hr
    rw [ext_get (l := r.val) (by simp) fun j hj => hr j (by simpa using hj)]
    split <;> simp_all
    omega
  · intro j hj
    simp only [modulus.reduce.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨u, hu, hu'⟩; step as ⟨v, hv, hv'⟩
    have hj : j.val < 9 := hj
    split <;> rename_i c' <;> simp only [c', if_true, if_false] at hc <;> rw [getElem!_pos _ _ (by simpa using hj)] <;> apply UScalar.eq_of_val_eq <;> apply congrArg BitVec.toNat <;> show a.bv ^^^ v.bv = _
    · have : k.bv = .allOnes 64 := BitVec.eq_of_toNat_eq (by simpa [hc] using hn)
      simp only [← hb, hv', hu', this]
      exact xor_keep _ _
    · have : k.bv = 0 := BitVec.eq_of_toNat_eq (by simpa [hc] using hn)
      simp [← ha, hv', this]

@[step] theorem power_of_two_spec (k : Usize) (m : Nine) (h1 : 1 < num m.val) (h : num m.val < 2 ^ 575) : modulus.power_of_two k m ⦃ r => num r.val = 2 ^ k.val % num m.val ⦄ := by
  unfold modulus.power_of_two modulus.power_of_two_loop
  apply range_loop (fun i (z : Nine) => num z.val = 2 ^ i % num m.val) (by simp) (by simp [num_cons, num_nil, Nat.mod_eq_of_lt h1])
  · intro i r z _ hi e inv
    simp only [modulus.power_of_two_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    have lt := Nat.mod_lt (2 ^ i.val) (show 0 < num m.val by omega)
    rw [pow_succ, Nat.mul_two, Nat.add_mod, ← inv, hb, ha, Nat.mod_eq_of_lt (by omega)]
    split
    · rw [Nat.mod_eq_of_lt ‹_›]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · intro r z e inv
    simpa [modulus.power_of_two_loop.body, e] using inv

end NistP.Small.Aeneas
