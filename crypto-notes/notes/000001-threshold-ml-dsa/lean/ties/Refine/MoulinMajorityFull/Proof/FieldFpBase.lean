import Refine.MoulinMajorityFull.Proof.FieldNat
import Refine.MoulinMajorityFull.Proof.FieldRead
import Rust.MoulinMajorityFull.Funs.Field
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Moulin
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

@[step] theorem P_spec : field.P ⦃ r => r.val = 16476570255361 ⦄ := by
  unfold field.P field.Q
  step*

theorem land_mask {m : ℕ} (hm : m < 2 ^ 64) (h4 : m % 4 = 1) : m &&& 18446744073709551613 = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases Nat.lt_or_ge i 64 with hi | hi
  · by_cases h1 : i = 1
    · subst h1
      have : m.testBit 1 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      simp [this]
    · have : Nat.testBit 18446744073709551613 i = true := by
        interval_cases i <;> first | omega | decide
      simp [this]
  · have : m.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hi))
    simp [this]

theorem u64_size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simpa using u64_size

@[step] theorem if_negative_spec (x m : U64) :
    field.if_negative x m ⦃ r => (x.val < 2 ^ 62 → r.val = 0) ∧ (2 ^ 64 - 2 ^ 62 ≤ x.val → m.val % 4 = 1 → r.val = m.val) ⦄ := by
  unfold field.if_negative
  step*
  have hx := x.hBounds
  constructor
  · intro h
    have : x.val >>> 62 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
    simp_all
  · intro h h4
    have : x.val >>> 62 = 3 := by rw [Nat.shiftRight_eq_div_pow]; simp at hx; omega
    simp_all [u64_size]
    exact land_mask m.hBounds h4

@[step] theorem less_p_spec (x : U64) (hx : x.val < 2 * 16476570255361) :
    field.less_p x ⦃ r => r.val = x.val % 16476570255361 ⦄ := by
  unfold field.less_p
  step*
  have hy : y.val = (x.val + (2 ^ 64 - 16476570255361)) % 2 ^ 64 := by
    rw [y_post, core.num.U64.wrapping_sub_val_eq, size64, i_post]
  rw [core.num.U64.wrapping_add_val_eq, size64]
  rcases Nat.lt_or_ge x.val 16476570255361 with h | h
  · have e1 : y.val = x.val + (2 ^ 64 - 16476570255361) := by rw [hy]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : i2.val = 16476570255361 := by rw [i2_post1 (by omega) (by rw [i1_post])]; exact i1_post
    rw [e1, e2, Nat.mod_eq_of_lt h]; omega
  · have e1 : y.val = x.val - 16476570255361 := by rw [hy]; omega
    have e2 : i2.val = 0 := i2_post (by omega)
    rw [e1, e2]; omega

theorem fpOf_mod (n : ℕ) : ((n % 16476570255361 : ℕ) : Fp) = (n : Fp) := ZMod.natCast_mod n _

theorem fp_add_spec' (a b : field.Fp) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => FpOk r ∧ fpOf r = fpOf a + fpOf b ⦄ := by
  unfold FpOk at ha hb
  unfold field.Fp.Insts.CoreOpsArithAddFpFp.add
  have hP : P = 16476570255361 := rfl
  step as ⟨i, hi⟩
  have ei : i.val = a.val + b.val := by
    rw [hi, core.num.U64.wrapping_add_val_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i1, hi1⟩
  refine ⟨?_, ?_⟩
  · unfold FpOk; rw [hi1]; exact Nat.mod_lt _ (by norm_num)
  · unfold fpOf; rw [hi1, fpOf_mod, ei]; push_cast; rfl

theorem fp_sub_spec' (a b : field.Fp) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => FpOk r ∧ fpOf r = fpOf a - fpOf b ⦄ := by
  unfold FpOk at ha hb
  unfold field.Fp.Insts.CoreOpsArithSubFpFp.sub
  step*
  simp only [P] at ha hb
  have hx : x.val = (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 := by
    rw [x_post, core.num.U64.wrapping_sub_val_eq, size64]
  have hr : i2.val = (x.val + i1.val) % 2 ^ 64 := by rw [i2_post, core.num.U64.wrapping_add_val_eq, size64]
  unfold FpOk fpOf
  rcases Nat.lt_or_ge a.val b.val with h | h
  · have e1 : x.val = a.val + (2 ^ 64 - b.val) := by rw [hx]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : i1.val = 16476570255361 := by rw [i1_post1 (by omega) (by rw [i_post])]; exact i_post
    have e3 : i2.val = a.val + 16476570255361 - b.val := by rw [hr, e1, e2]; omega
    rw [e3]
    refine ⟨by simp only [P]; omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    simp
  · have e1 : x.val = a.val - b.val := by rw [hx]; omega
    have e2 : i1.val = 0 := i1_post (by omega)
    have e3 : i2.val = a.val - b.val := by rw [hr, e1, e2, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [e3]
    refine ⟨by simp only [P]; omega, ?_⟩
    rw [Nat.cast_sub h]

theorem fp_neg_spec' (a : field.Fp) (ha : FpOk a) :
    field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => FpOk r ∧ fpOf r = - fpOf a ⦄ := by
  unfold field.Fp.Insts.CoreOpsArithNegFp.neg
  have h0 : FpOk field.Fp.ZERO := by unfold FpOk field.Fp.ZERO; simp
  have z0 : fpOf field.Fp.ZERO = 0 := by unfold fpOf field.Fp.ZERO; simp
  have := fp_sub_spec' field.Fp.ZERO a h0 ha
  rw [z0, zero_sub] at this
  exact this

@[step] theorem BARRETT_spec : field.BARRETT ⦃ r => r.val = 1230984925218424036 ⦄ := by
  unfold field.BARRETT
  step*

@[step] theorem fp_reduce_wide_spec' (x : U128) (hx : x.val < 2 ^ 100) :
    field.Fp.reduce_wide x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ := by
  have hi : x.val >>> 40 < 2 ^ 60 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by omega)
  set e := x.val / 2 ^ 40 * 1230984925218424036 / 2 ^ 64 with he
  have hb := fp_estimate hx he
  have he64 : e < 2 ^ 64 := by rw [he]; exact Nat.div_lt_of_lt_mul (by rw [Nat.shiftRight_eq_div_pow] at hi; nlinarith)
  have h10 : ∀ i10 : U64, i10.val = (x.val % 2 ^ 64 + (2 ^ 64 - e * 16476570255361 % 2 ^ 64)) % 2 ^ 64 →
      i10.val = x.val - e * 16476570255361 := by
    intro i10 h; rw [h]; omega
  unfold field.Fp.reduce_wide
  step*
  all_goals
    have v1 : i1.val = x.val >>> 40 := by
      rw [i1_post, UScalar.cast_val_eq, i_post]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have v2 : i2.val = x.val >>> 40 := by
      rw [i2_post, UScalar.cast_val_eq, v1]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have v4 : i4.val = 1230984925218424036 := by rw [i4_post, UScalar.cast_val_eq, i3_post]; simp
    have v6 : i6.val = e := by rw [i6_post, i5_post, v2, v4, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have ve : estimate.val = e := by rw [estimate_post, UScalar.cast_val_eq, v6]; simp; omega
    have v7 : i7.val = x.val % 2 ^ 64 := by rw [i7_post, UScalar.cast_val_eq]; simp
    have v9 : i9.val = e * 16476570255361 % 2 ^ 64 := by
      rw [i9_post, core.num.U64.wrapping_mul_val_eq, ve, i8_post, size64]
    have v10 : i10.val = x.val - e * 16476570255361 :=
      h10 i10 (by rw [i10_post, core.num.U64.wrapping_sub_val_eq, v7, v9, size64])
  · rw [v10]; omega
  · have v11 : i11.val = x.val % 16476570255361 := by
      rw [i11_post, v10]
      conv_rhs => rw [← Nat.sub_add_cancel hb.1]
      rw [Nat.add_mul_mod_self_right]
    refine ⟨?_, ?_⟩
    · unfold FpOk; rw [v11]; exact Nat.mod_lt _ (by norm_num)
    · unfold fpOf; rw [v11, fpOf_mod]

@[step] theorem fp_mul_spec' (a b : field.Fp) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => FpOk r ∧ fpOf r = fpOf a * fpOf b ⦄ := by
  unfold FpOk at ha hb
  simp only [P] at ha hb
  have hab : a.val * b.val < 2 ^ 100 := by nlinarith
  unfold field.Fp.Insts.CoreOpsArithMulFpFp.mul
  step*
  have v : i2.val = a.val * b.val := by
    rw [i2_post, i_post, i1_post, UScalar.cast_val_eq, UScalar.cast_val_eq]; simp
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨r_post, ?_⟩
  rw [r_post1, v]; unfold fpOf; push_cast; rfl

@[step] theorem fp_reduce_spec' (x : U64) : field.Fp.reduce x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ := by
  unfold field.Fp.reduce
  step*

theorem u128_size : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem size128 : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simpa using u128_size

@[step] theorem WORD_spec : field.WORD ⦃ r => r.val = 4406634015402 ⦄ := by
  unfold field.WORD
  step*

@[step] theorem fp_reduce_sum_spec' (x : U128) (hx : x.val < 2 ^ 120) :
    field.Fp.reduce_sum x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ := by
  have hf := fp_fold hx
  have hq : x.val / 2 ^ 64 < 2 ^ 56 := Nat.div_lt_of_lt_mul (by omega)
  unfold field.Fp.reduce_sum
  step*
  all_goals
    have v1 : i1.val = x.val / 2 ^ 64 := by
      rw [i1_post, UScalar.cast_val_eq, i_post, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have v2 : i2.val = x.val / 2 ^ 64 := by
      rw [i2_post, UScalar.cast_val_eq, v1]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have v6 : i6.val = x.val % 2 ^ 64 := by
      rw [i6_post, i5_post, UScalar.cast_val_eq, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
    have v7 : i7.val = x.val / 2 ^ 64 * 4406634015402 + x.val % 2 ^ 64 := by
      rw [i7_post, core.num.U128.wrapping_add_val_eq, i4_post, v2, i3_post, v6]
      exact Nat.mod_eq_of_lt (by rw [size128]; omega)
  · rw [v7]; exact hf.1
  · refine ⟨r_post, ?_⟩
    rw [r_post1, v7, ← fpOf_mod, hf.2, fpOf_mod]
end Refine.MoulinMajorityFull
