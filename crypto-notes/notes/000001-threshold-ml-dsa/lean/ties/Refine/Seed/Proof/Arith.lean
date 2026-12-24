import Refine.Seed.Statement.Field
import Rust.Std.Spec

/-! # Arithmetic of single values -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed

theorem u32_size : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem size32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by simpa using u32_size
theorem u64_size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simpa using u64_size
theorem P_val : field.P.val = 3329 := by unfold field.P; rfl

/-- Barrett's estimate floor(x m / 2^43), with m = floor(2^43 / 3329), is the quotient x / 3329 or one less. -/
theorem barrett {x : ℕ} (hx : x < 2 ^ 32) :
    x / 3329 ≤ x * 2642262848 / 2 ^ 43 + 1 ∧ x * 2642262848 / 2 ^ 43 ≤ x / 3329 := by
  omega

@[step] theorem reduce_spec (x : U32) : field.reduce x ⦃ r => r.val = x.val % 3329 ⦄ := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa using this
  have hq := barrett hx
  unfold field.reduce
  step*
  have v0 : i.val = x.val := by
    rw [i_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have v1 : i1.val = x.val * 2642262848 := by
    rw [i1_post, core.num.U64.wrapping_mul_val_eq, size64, v0]; simp; omega
  have v2 : i2.val = x.val * 2642262848 / 2 ^ 43 := by rw [i2_post, v1, Nat.shiftRight_eq_div_pow]
  have vt : t.val = x.val * 2642262848 / 2 ^ 43 := by
    rw [t_post, UScalar.cast_val_eq, v2]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have v3 : i3.val = x.val * 2642262848 / 2 ^ 43 * 3329 := by
    rw [i3_post, core.num.U32.wrapping_mul_val_eq, size32, vt, P_val]; exact Nat.mod_eq_of_lt (by omega)
  have v4 : i4.val = x.val - x.val * 2642262848 / 2 ^ 43 * 3329 := by
    rw [i4_post, core.num.U32.wrapping_sub_val_eq, size32, v3]; omega
  have vr : r.val = (i4.val + (2 ^ 32 - 3329)) % 2 ^ 32 := by
    rw [r_post, core.num.U32.wrapping_sub_val_eq, size32, P_val]
  have v5 : i5.val = r.val / 2 ^ 31 := by rw [i5_post, Nat.shiftRight_eq_div_pow]
  have v6 : i6.val = (2 ^ 32 - i5.val) % 2 ^ 32 := by
    rw [i6_post, core.num.U32.wrapping_sub_val_eq, size32]; simp
  have v7 : i7.val = 3329 &&& i6.val := by rw [i7_post, UScalar.val_and, P_val]
  have v8 : i8.val = (r.val + i7.val) % 2 ^ 32 := by
    rw [i8_post, core.num.U32.wrapping_add_val_eq, size32]
  have hd := Nat.div_add_mod x.val 3329
  have hm := Nat.mod_lt x.val (show 3329 > 0 by norm_num)
  have ht : t.val = x.val / 3329 ∨ t.val + 1 = x.val / 3329 := by rw [vt]; omega
  have v4' : i4.val = x.val - t.val * 3329 := by rw [v4, vt]
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  clear v0 v1 v2 v3 v4 vt hq
  rcases Nat.lt_or_ge i4.val 3329 with h | h
  · have er : r.val = i4.val + (2 ^ 32 - 3329) := by rw [vr]; exact Nat.mod_eq_of_lt (by omega)
    have e5 : i5.val = 1 := by rw [v5, er]; omega
    have e6 : i6.val = 2 ^ 32 - 1 := by rw [v6, e5]; norm_num
    have e7 : i7.val = 3329 := by rw [v7, e6, Nat.and_two_pow_sub_one_eq_mod]
    have e8 : i8.val = i4.val := by rw [v8, er, e7]; omega
    rw [e8, Nat.mod_eq_of_lt (by omega)]; omega
  · have er : r.val = i4.val - 3329 := by rw [vr]; omega
    have e5 : i5.val = 0 := by rw [v5, er]; omega
    have e6 : i6.val = 0 := by rw [v6, e5]; simp
    have e7 : i7.val = 0 := by rw [v7, e6]; simp
    have e8 : i8.val = i4.val - 3329 := by rw [v8, er, e7]; omega
    rw [e8, Nat.mod_eq_of_lt (by omega)]; omega

theorem fv_mod (n : ℕ) : ((n % 3329 : ℕ) : F) = (n : F) := ZMod.natCast_mod n _

@[step] theorem add_spec (a b : U16) : field.add a b ⦃ r => r.val < 3329 ∧ fv r = fv a + fv b ⦄ := by
  have ha : a.val < 2 ^ 16 := by have := a.hBounds; simpa using this
  have hb : b.val < 2 ^ 16 := by have := b.hBounds; simpa using this
  unfold field.add
  step*
  have e : i2.val = a.val + b.val := by
    rw [i2_post, i_post, i1_post, UScalar.cast_val_eq, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [r_post]; omega, ?_⟩
  unfold fv; rw [r_post, fv_mod, e]; push_cast; rfl

@[step] theorem sub_spec (a b : U16) (h : b.val ≤ a.val + 3329) :
    field.sub a b ⦃ r => r.val < 3329 ∧ fv r = fv a - fv b ⦄ := by
  have ha : a.val < 2 ^ 16 := by have := a.hBounds; simpa using this
  have hb : b.val < 2 ^ 16 := by have := b.hBounds; simpa using this
  have hP := P_val
  have ca : (UScalar.cast .U32 a).val = a.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have cb : (UScalar.cast .U32 b).val = b.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  unfold field.sub
  step*
  have e : i3.val = a.val + 3329 - b.val := by rw [i3_post, i1_post, i_post, i2_post, ca, cb, hP]
  refine ⟨by rw [r_post]; omega, ?_⟩
  unfold fv; rw [r_post, fv_mod, e, Nat.cast_sub (by omega)]; push_cast
  ring

@[step] theorem mul_spec (a b : U16) : field.mul a b ⦃ r => r.val < 3329 ∧ fv r = fv a * fv b ⦄ := by
  have ha : a.val < 2 ^ 16 := by have := a.hBounds; simpa using this
  have hb : b.val < 2 ^ 16 := by have := b.hBounds; simpa using this
  unfold field.mul
  step*
  have e : i2.val = a.val * b.val := by
    rw [i2_post, i_post, i1_post, UScalar.cast_val_eq, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [r_post]; omega, ?_⟩
  unfold fv; rw [r_post, fv_mod, e]; push_cast; rfl

/-- One more bit of the exponent 3327, read from the top. -/
theorem exponent_step (k : ℕ) (hk : k < 12) :
    3327 / 2 ^ (12 - (k + 1)) = 2 * (3327 / 2 ^ (12 - k)) + 3327 / 2 ^ (11 - k) % 2 := by
  interval_cases k <;> rfl

/-- Fermat's little theorem, with 0 sent to 0. -/
theorem pow_eq_inv (x : F) : x ^ 3327 = x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]
    exact ZMod.pow_card_sub_one_eq_one h

/-- Square and multiply over the bits of 3327 from the top: before turn k the word holds a to the top k bits. -/
@[step] theorem inverse_spec (a : U16) : field.inverse a ⦃ r => r.val < 3329 ∧ fv r = (fv a)⁻¹ ⦄ := by
  have hP := P_val
  unfold field.inverse field.inverse_loop
  refine Rust.span_loop Rust.steps32 _ (fun k (s : U16) => s.val < 3329 ∧ fv s = fv a ^ (3327 / 2 ^ (12 - k))) _ _ _ _
    ⟨by simp, by simp [fv]⟩ ?_ ?_
  · rintro k it it' s - hk e ⟨h3, h4⟩
    have hk' : k.val < 12 := by simpa using hk
    have bit : ∀ (i i1 i2 i3 : U32), i.val = field.P.val - 2 → i1.val = 11 - k.val →
        i2.val = i.val >>> i1.val → i3.val = (i2 &&& 1#u32).val → i3.val = 3327 / 2 ^ (11 - k.val) % 2 := by
      intro i i1 i2 i3 a0 a1 a2 a3
      rw [a3, UScalar.val_and, a2, a0, hP, a1, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    unfold field.inverse_loop.body
    simp only [e, bind_tc_ok]
    step*
    · have hb := bit i i1 i2 i3 i_post i1_post i2_post i3_post
      have h1 : i3.val = 1 := by simp [‹i3 = 1#u32›]
      refine .inl ⟨_, rfl, result2_post, ?_⟩
      rw [result2_post1, result1_post1, h4, exponent_step _ hk', ← hb, h1]; ring
    · have hb := bit i i1 i2 i3 i_post i1_post i2_post i3_post
      have h0 : i3.val = 0 := by
        have : i3.val ≠ 1 := fun h => ‹¬i3 = 1#u32› (UScalar.eq_of_val_eq (by simpa using h))
        omega
      refine .inl ⟨_, rfl, result1_post, ?_⟩
      rw [result1_post1, h4, exponent_step _ hk', ← hb, h0]; ring
  · rintro it it' s e ⟨h3, h4⟩
    unfold field.inverse_loop.body
    simp only [e, bind_tc_ok]
    step*
    exact ⟨_, rfl, h3, by rw [h4, ← pow_eq_inv]; norm_num⟩

theorem arithmetic : Arithmetic := ⟨reduce_spec, add_spec, sub_spec, mul_spec, inverse_spec⟩

end Refine.Seed.Proof
