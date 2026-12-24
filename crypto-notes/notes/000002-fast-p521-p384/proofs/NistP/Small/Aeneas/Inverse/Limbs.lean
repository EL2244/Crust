import NistP.Small.Aeneas.Inverse.Update
/-! # From words to limbs and back -/
namespace NistP.Small.Aeneas.Inverse
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion

theorem testBit_number : ∀ (x : List Isa.W) (v : ℕ), (number x).testBit v = (x.getD (v / 64) 0).toNat.testBit (v % 64)
  | [], v => by simp [number]
  | w :: r, v => by
    rw [number, Nat.add_comm, Nat.testBit_two_pow_mul_add _ w.isLt]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [testBit_number r, show v / 64 = (v - 64) / 64 + 1 by omega, show v % 64 = (v - 64) % 64 by omega]; rfl

theorem testBit_num (x : List U64) (v : ℕ) : (num x).testBit v = x[v / 64]!.val.testBit (v % 64) := by
  rw [num, testBit_number, wl]; cases h : x[v / 64]? <;> simp [h]

theorem high (x : U64) {k : ℕ} (h : 64 ≤ k) : x.val.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) h))

@[step] theorem limbs_spec (w : Nine) : modulus.limbs w ⦃ r => nl r.val = limbs60 (num w.val) ⦄ := by
  refine spec_mono (array_spec _ _ _ _ _ (fun i r => r.val = num w.val / 2 ^ (60 * i) % 2 ^ 60) (by simp [core.default.DefaultU64]) fun n hi => ?_) fun a h => ?_
  · show modulus.limbs.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call _ _ ⦃ _ ⦄
    unfold modulus.limbs.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
    step*
    have m : i13.val = 2 ^ 60 - 1 := congrArg BitVec.toNat i13_post
    have e2 : i2 = w.val[60 * n.val / 64]! := by rw [i2_post]; simp_lists; simp [*]
    have e7 : i7 = w.val[60 * n.val / 64 + 1]! := by rw [i7_post]; simp_lists; simp [*]
    refine Nat.eq_of_testBit_eq fun k => ?_
    simp only [UScalar.val_and, UScalar.val_or, i12_post, i4_post, i11_post, i8_post, i10_post, i9_post, i3_post, i_post, m, U64.size, U64.numBits, UScalarTy.numBits,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, testBit_num]
    by_cases c : k < 60 <;> simp only [c, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]
    by_cases d : 60 * n.val % 64 + k < 64
    · rw [show (k + 60 * n.val) / 64 = 60 * n.val / 64 by omega, show (k + 60 * n.val) % 64 = 60 * n.val % 64 + k by omega, ← e2]
      by_cases e : k ≥ 63 - 60 * n.val % 64 <;> simp [e]; omega
    · rw [show (k + 60 * n.val) / 64 = 60 * n.val / 64 + 1 by omega, show (k + 60 * n.val) % 64 = k - (63 - 60 * n.val % 64) - 1 by omega, ← e7, high _ (by omega)]
      simp [show k < 64 by omega, show 63 - 60 * n.val % 64 ≤ k by omega, show k - (63 - 60 * n.val % 64) < 64 by omega, show 1 ≤ k - (63 - 60 * n.val % 64) by omega]
  · refine List.ext_getElem (by simp [nl, limbs60]) fun j h1 h2 => ?_
    have j9 : j < 9 := by simpa [limbs60] using h2
    have := h j j9
    simp only [nl, limbs60, List.getElem_map, List.getElem_range, ← this]; congr 1; simp_lists

theorem leave_spec (veil : U64) (d : Nine) : modulus.inverse_loop1 ⟨0#usize, 9#usize⟩ veil d (Array.repeat 9#usize 0#u64) ⦃ z =>
    (∀ l < 9, 0 ≤ sv veil d.val l ∧ sv veil d.val l < 2 ^ 60) → num z.val = Cert.Inv.num 60 (sv veil d.val) 0 9 ⦄ := by
  refine range_spec _ (fun i (z : Nine) => (∀ l < 9, 0 ≤ sv veil d.val l ∧ sv veil d.val l < 2 ^ 60) → num z.val = Cert.Inv.num 60 (sv veil d.val) 0 i) _ 9
    (fun it z e le h => ?_) _ _ rfl rfl fun _ => by simp [num, wl, number, Cert.Inv.num]
  unfold modulus.inverse_loop1.body
  by_cases c : it.start.val < it.end.val
  swap
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho⟩
    subst ho; rw [show it.start.val = 9 by omega] at h; simpa using h
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, h1, h2⟩
  subst ho
  step*
  refine ⟨by omega, h1, h2, fun s => ?_⟩
  have or : num a.val = num z.val ||| i2.val <<< (60 * it.start.val) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    have e9 : i9.val = i2.val := by rw [i9_post, i2_post]
    have e7 : i7 = z.val[i6.val]! := by rw [i7_post]; simp_lists
    have e16 : i16 = z.val[i15.val]! := by rw [i16_post, z1_post]; simp_lists
    rw [Nat.testBit_or, testBit_num, testBit_num, Nat.testBit_shiftLeft, a_post, z1_post]
    by_cases p : k / 64 = i15.val
    · rw [show ((Std.Array.set z i6 i8).set i15 i17).val[k / 64]! = i17 by rw [p]; simp_lists, p, ← e16]
      simp only [i17_post, UScalar.val_or, i13_post, i10_post, e9, Nat.testBit_or, Nat.testBit_shiftRight]
      rw [show 1 + (i12.val + k % 64) = k - 60 * it.start.val by omega]; simp [show 60 * it.start.val ≤ k by omega]
    by_cases q : k / 64 = i6.val
    · rw [show ((Std.Array.set z i6 i8).set i15 i17).val[k / 64]! = i8 by rw [q]; simp_lists, q, ← e7]
      simp only [i8_post, UScalar.val_or, i5_post, Nat.testBit_or, Nat.testBit_shiftLeft, U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow]
      by_cases r : i4.val ≤ k % 64
      · rw [show k % 64 - i4.val = k - 60 * it.start.val by omega]; simp [r, show k % 64 < 64 by omega, show 60 * it.start.val ≤ k by omega]
      · simp [r, show ¬ 60 * it.start.val ≤ k by omega]
    · rw [show ((Std.Array.set z i6 i8).set i15 i17).val[k / 64]! = z.val[k / 64]! by simp_lists]
      by_cases r : 60 * it.start.val ≤ k
      · rw [high i2 (by omega)]; simp
      · simp [r]
  have b := Cert.Inv.num_bounds (b := 60) (s := 0) (n := it.start.val) (v := sv veil d.val) fun l hl => by simpa using s l (by omega)
  have lt : num z.val < 2 ^ (60 * it.start.val) := by have := h s; zify; omega
  have e2 : sv veil d.val it.start.val = i2.val := by
    have := (s it.start.val (by omega)).1
    have e : d.val[it.start.val]!.bv ^^^ veil.bv = i2.bv := by rw [show d.val[it.start.val]! = i1 by rw [i1_post]; simp_lists]; exact i2_post1.symm
    rw [sv, e] at this ⊢; rw [BitVec.toInt_eq_toNat_cond] at this ⊢; have lt := i2.bv.isLt; simp only [U64.bv_toNat] at *; split_ifs at this ⊢ <;> omega
  rw [or, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lt, Cert.Inv.num, ← h s, Nat.zero_add, e2, Nat.shiftLeft_eq]; push_cast; ring

end NistP.Small.Aeneas.Inverse
