import Refine.MoulinMajorityFull.Proof.FieldFqBase
open Common
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full

theorem fq_mul_base (a b : field.Fq) (ha : FqOk a) (hb : FqOk b) :
    field.Fq.Insts.CoreOpsArithMulFqFq.mul a b ⦃ r => FqOk r ∧ fqOf r = fqOf a * fqOf b ⦄ := by
  unfold FqOk q at ha hb
  unfold field.Fq.Insts.CoreOpsArithMulFqFq.mul
  step as ⟨i, hi⟩
  have ei : i.val = a.val := by rw [hi, UScalar.cast_val_eq]; simp; omega
  step as ⟨i1, hi1⟩
  have ei1 : i1.val = b.val := by rw [hi1, UScalar.cast_val_eq]; simp; omega
  have hm : a.val * b.val < 8380417 * 8380417 := Nat.mul_lt_mul'' ha hb
  step as ⟨i2, hi2⟩
  refine spec_mono (fq_reduce_spec' i2) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, hi2, ei, ei1]
  unfold fqOf
  push_cast
  rfl

theorem fq_leading (x : U32) : (core.num.U32.leading_zeros x).val = 32 - Nat.size x.val := by
  have hs : Nat.size x.val ≤ 32 := Nat.size_le.2 x.bv.isLt
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
  · next h =>
    have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
    show (32 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega

theorem fq_shift_step (n k : ℕ) : n >>> k = 2 * (n >>> (k + 1)) + (n >>> k) % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem fq_pow_loop (a : field.Fq) (ha : FqOk a) (e : U32) (r : field.Fq) (i : U32) (hr : FqOk r) (hi : i.val ≤ 32)
    (hv : fqOf r = fqOf a ^ (e.val >>> i.val)) :
    field.Fq.pow_loop a e r i ⦃ y => FqOk y ∧ fqOf y = fqOf a ^ e.val ⦄ := by
  unfold field.Fq.pow_loop
  refine loop.spec_decr_nat (fun x => x.2.val)
    (fun x => FqOk x.1 ∧ x.2.val ≤ 32 ∧ fqOf x.1 = fqOf a ^ (e.val >>> x.2.val)) _ _ _ ?_ ⟨hr, hi, hv⟩
  rintro ⟨r, i⟩ ⟨h1, h3, h2⟩
  dsimp only at h1 h2 h3 ⊢
  unfold field.Fq.pow_loop.body
  split <;> rename_i hpos
  · have hp : 0 < i.val := by scalar_tac
    clear hpos
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2, _⟩
    step as ⟨i3, hi3, _⟩
    have eb : i3.val = (e.val >>> i1.val) % 2 := by rw [hi3, UScalar.val_and, hi2]; simp [Nat.and_one_is_mod]
    have es := fq_shift_step e.val i1.val
    rw [show i1.val + 1 = i.val by omega] at es
    split <;> rename_i hbit
    · have b1 : (e.val >>> i1.val) % 2 = 1 := by rw [← eb, hbit]; rfl
      step with fq_mul_base as ⟨f, hf1, hf2⟩
      step with fq_mul_base as ⟨r1, hr1, hr2⟩
      refine ⟨hr1, by omega, ?_, by omega⟩
      rw [hr2, hf2, h2, es, b1, pow_add, pow_mul, pow_one]
      ring
    · have b0 : (e.val >>> i1.val) % 2 = 0 := by
        have : i3.val ≠ 1 := fun h => hbit (UScalar.eq_of_val_eq (by simpa using h))
        omega
      step with fq_mul_base as ⟨r1, hr1, hr2⟩
      refine ⟨hr1, by omega, ?_, by omega⟩
      rw [hr2, h2, es, b0, add_zero, pow_mul]
      ring
  · have hp : i.val = 0 := by scalar_tac
    clear hpos
    simp only [spec_ok]
    rw [hp, Nat.shiftRight_zero] at h2
    exact ⟨h1, h2⟩

theorem fq_pow_base (a : field.Fq) (e : U32) (ha : FqOk a) :
    field.Fq.pow a e ⦃ r => FqOk r ∧ fqOf r = fqOf a ^ e.val ⦄ := by
  unfold field.Fq.pow
  have hl := fq_leading e
  have hs : Nat.size e.val ≤ 32 := Nat.size_le.2 e.bv.isLt
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  have ei1 : i1.val = Nat.size e.val := by rw [hi1, hi, hl]; simp; omega
  refine fq_pow_loop a ha e _ i1 ?_ (by omega) ?_
  · unfold field.Fq.ONE FqOk; decide
  · rw [ei1, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_size_self _), pow_zero]
    unfold field.Fq.ONE fqOf; simp

instance fq_prime : Fact (Nat.Prime q) := ⟨by norm_num⟩

theorem zq_pow_inv (a : Fq) : a ^ (8380417 - 2) = a⁻¹ := by
  by_cases h : a = 0
  · subst h; simp
  · have h1 := ZMod.pow_card_sub_one_eq_one h
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact h1

theorem fq_inv_base (a : field.Fq) (ha : FqOk a) : field.Fq.inv a ⦃ r => FqOk r ∧ fqOf r = (fqOf a)⁻¹ ⦄ := by
  unfold field.Fq.inv
  have eQ : field.Q.val = 8380417 := by unfold field.Q; rfl
  step*
  refine spec_mono (fq_pow_base a i ha) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, i_post, eQ]
  exact zq_pow_inv (fqOf a)

theorem tmod_q (x : ℤ) : -8380417 < x.tmod 8380417 ∧ x.tmod 8380417 < 8380417 ∧ (x.tmod 8380417 - x) % 8380417 = 0 := by
  by_cases h : 0 ≤ x
  · rw [Int.tmod_eq_emod_of_nonneg h]; omega
  · have h' : 0 ≤ -x := by omega
    have e1 := Int.tmod_eq_emod_of_nonneg (b := 8380417) h'
    have e2 := Int.neg_tmod (-x) 8380417
    rw [neg_neg] at e2
    rw [e2, e1]; omega

theorem fq_from_i64_base (x : I64) : field.Fq.from_i64 x ⦃ r => FqOk r ∧ fqOf r = (x.val : Fq) ⦄ := by
  unfold field.Fq.from_i64
  have eQ : (UScalar.hcast .I64 field.Q).val = 8380417 := by unfold field.Q; rfl
  have hx := x.hBounds
  step as ⟨i, hi⟩
  have ei : i.val = 8380417 := by rw [hi]; exact eQ
  step as ⟨i1, hi1⟩
  obtain ⟨c1, c2, c3⟩ := tmod_q x.val
  rw [ei] at hi1
  step as ⟨i2, hi2⟩
  have ei2 : i2.val = 8380417 := by rw [hi2]; exact eQ
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have ei4 : i4.val = 8380417 := by rw [hi4]; exact eQ
  step as ⟨i5, hi5⟩
  have e5 : i5.val = i3.val % 8380417 := by rw [hi5, ei4]; exact Int.tmod_eq_emod_of_nonneg (by omega)
  step as ⟨i6, hi6⟩
  have e6 : (i6.val : ℤ) = i5.val := by rw [hi6]; simp [IScalar.hcast_val_eq]; omega
  refine ⟨by unfold FqOk q; omega, ?_⟩
  have h3 : (i6.val : ℤ) = x.val % 8380417 := by omega
  rw [fqOf_of_int h3]
end Refine.MoulinMajorityFull
