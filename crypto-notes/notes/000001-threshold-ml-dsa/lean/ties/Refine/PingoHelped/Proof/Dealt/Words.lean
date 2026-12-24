import Refine.PingoHelped.Statement.DealtFields
import Refine.Pingo.Proof.Steps.Read
import Refine.Glaze.Proof.Fixed.Words
/-! # Words of the prime field -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar

theorem p_val : p = 1208925819614629174706083 := by norm_num [p]
theorem size128 : UScalar.size .U128 = 2 ^ 128 := by rw [size_eq]; rfl
theorem size128' : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem P_spec : fp.P ⦃ r => r.val = p ⦄ := by
  unfold fp.P
  step as ⟨i, hi, _⟩
  have : i.val = 2 ^ 80 := by rw [hi]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  step as ⟨j, hj⟩
  rw [p]; omega
theorem LOW_spec : fp.LOW ⦃ r => r.val = 2 ^ 80 - 1 ⦄ := by
  unfold fp.LOW
  step as ⟨i, hi, _⟩
  have : i.val = 2 ^ 80 := by rw [hi]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  step as ⟨j, hj⟩
  omega
theorem raise_spec (x : U128) : fp.raise x ⦃ r => r.val = if 2 ^ 127 ≤ x.val then (x.val + p) % 2 ^ 128 else x.val ⦄ := by
  unfold fp.raise
  have hx : x.val < 2 ^ 128 := x.hBounds
  step as ⟨i, hi, _⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i2, h2, _⟩
  have e1 : (UScalar.hcast .I64 i).val = Int.bmod (i.val : ℤ) (2 ^ 64) := by simp [UScalar.hcast_val_eq]
  have m : Mask (IScalar.hcast .U64 i2) (2 ^ 127 ≤ x.val) := mask_of_sign (by
    rw [h2, shr_sign _ (k := 63) rfl, e1, hi, Nat.shiftRight_eq_div_pow]
    refine if_congr ?_ rfl rfl
    rw [Int.bmod_def]; simp only [Nat.reducePow, Nat.cast_ofNat] at *; omega) _
  step as ⟨mask, hm⟩
  subst hm
  step as ⟨i6, h6, _⟩
  step with P_spec as ⟨i7, h7⟩
  have c4 := m.and_left 65535#u64
  have c9 := m.and_left (UScalar.cast .U64 i7)
  have v6 : i6.val = (if 2 ^ 127 ≤ x.val then 65535 else 0) * 2 ^ 64 := by
    rw [h6, UScalar.cast_val_eq, c4]; split <;> simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  have v10 : (UScalar.cast .U128 (IScalar.hcast .U64 i2 &&& UScalar.cast .U64 i7)).val = if 2 ^ 127 ≤ x.val then 2 ^ 64 - 93 else 0 := by
    rw [UScalar.cast_val_eq, c9, UScalar.cast_val_eq, h7, p_val]; split <;> simp
  have o : (i6 ||| UScalar.cast .U128 (IScalar.hcast .U64 i2 &&& UScalar.cast .U64 i7)).val = if 2 ^ 127 ≤ x.val then p else 0 := by
    rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 64) (by rw [v10]; split <;> omega) v6, v10, p_val]; split <;> norm_num
  rw [core.num.U128.wrapping_add_val_eq, o, size128]
  split
  · rfl
  · exact Nat.mod_eq_of_lt hx
theorem wadd {x y : U128} (h : x.val + y.val < 2 ^ 128) : (core.num.U128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.U128.wrapping_add_val_eq, size128, Nat.mod_eq_of_lt h]
theorem wmul {x y : U128} (h : x.val * y.val < 2 ^ 128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.U128.wrapping_mul_val_eq, size128, Nat.mod_eq_of_lt h]
/-- A difference of two numbers below 2^81, raised by p if it is negative. -/
theorem raise_sub (x y : U128) (hx : x.val < 2 ^ 81) (hy : y.val ≤ p) :
    fp.raise (core.num.U128.wrapping_sub x y) ⦃ r => r.val = if y.val ≤ x.val then x.val - y.val else x.val + p - y.val ⦄ := by
  refine spec_mono (raise_spec _) fun r hr => ?_
  rw [core.num.U128.wrapping_sub_val_eq, size128] at hr
  rw [p_val] at *
  split at hr <;> split <;> omega
theorem fold_once {x i j : U128} (hi : i.val = 2 ^ 80 - 1) (hj : j.val = x.val >>> 80) :
    (core.num.U128.wrapping_add (x &&& i) (core.num.U128.wrapping_mul j 93#u128)).val = x.val % 2 ^ 80 + x.val / 2 ^ 80 * 93 := by
  have hx : x.val < 2 ^ 128 := x.hBounds
  rw [Nat.shiftRight_eq_div_pow] at hj
  have m : (core.num.U128.wrapping_mul j 93#u128).val = x.val / 2 ^ 80 * 93 := by rw [wmul (by rw [hj]; show _ * 93 < _; omega), hj]; rfl
  rw [wadd (by rw [m, and_low hi]; omega), m, and_low hi]
theorem fold_spec (x : U128) : fp.fold x ⦃ r => r.val = x.val % p ⦄ := by
  unfold fp.fold
  have hx : x.val < 2 ^ 128 := x.hBounds
  step with LOW_spec as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i2, h2, _⟩
  step with LOW_spec as ⟨i4, h4⟩
  step as ⟨i6, h6, _⟩
  step with P_spec as ⟨i8, h8⟩
  have e1 := fold_once hi h2
  have e2 := fold_once h4 h6
  rw [e1] at e2
  generalize core.num.U128.wrapping_add (_ &&& i4) _ = t at e2 ⊢
  have b : t.val < 2 ^ 80 + 93 ∧ ∃ k, x.val = t.val + k * p := by
    rw [e2, p_val]; exact ⟨by omega, x.val / 2 ^ 80 + (x.val % 2 ^ 80 + x.val / 2 ^ 80 * 93) / 2 ^ 80, by omega⟩
  obtain ⟨b, k, e⟩ := b
  refine spec_mono (raise_sub t i8 (by omega) h8.le) fun r hr => ?_
  rw [hr, h8, e, Nat.add_mul_mod_self_right, p_val]
  split <;> omega
theorem wide_spec (a b : U128) (ha : a.val < 2 ^ 80) (hb : b.val < 2 ^ 80) :
    fp.Fp.wide a b ⦃ r => r.val < 2 ^ 88 ∧ (r.val : Fp) = a.val * b.val ⦄ := by
  unfold fp.Fp.wide
  simp only [lift, bind_tc_ok]
  have c (x : U128) : (UScalar.cast .U128 (UScalar.cast .U64 x)).val = x.val % 2 ^ 64 := by
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by norm_num)).trans (by norm_num))
  have ca := c a
  have cb := c b
  generalize UScalar.cast .U128 (UScalar.cast .U64 a) = a0 at ca ⊢
  generalize UScalar.cast .U128 (UScalar.cast .U64 b) = b0 at cb ⊢
  step as ⟨a1, h1, _⟩
  step as ⟨b1, h2, _⟩
  rw [Nat.shiftRight_eq_div_pow] at h1 h2
  have la : a0.val < 2 ^ 64 := by omega
  have lb : b0.val < 2 ^ 64 := by omega
  have ua : a1.val < 2 ^ 16 := by omega
  have ub : b1.val < 2 ^ 16 := by omega
  have p0 : a0.val * b0.val < 2 ^ 128 := by nlinarith
  have p1 : a0.val * b1.val < 2 ^ 80 := by nlinarith
  have p2 : a1.val * b0.val < 2 ^ 80 := by nlinarith
  have p3 : a1.val * b1.val < 2 ^ 32 := by nlinarith
  have prod : a.val * b.val = a0.val * b0.val + 2 ^ 64 * (a0.val * b1.val + a1.val * b0.val + 2 ^ 64 * (a1.val * b1.val)) := by
    rw [show a.val = a0.val + 2 ^ 64 * a1.val by omega, show b.val = b0.val + 2 ^ 64 * b1.val by omega]; ring
  have small : a.val * b.val < 2 ^ 160 := by nlinarith
  have m0 := wmul p0
  have m1 := wmul (p1.trans (by norm_num))
  have m2 := wmul (p2.trans (by norm_num))
  have m3 := wmul (p3.trans (by norm_num))
  generalize core.num.U128.wrapping_mul a0 b0 = low at m0 ⊢
  generalize core.num.U128.wrapping_mul a0 b1 = x1 at m1 ⊢
  generalize core.num.U128.wrapping_mul a1 b0 = x2 at m2 ⊢
  generalize core.num.U128.wrapping_mul a1 b1 = x3 at m3 ⊢
  rw [← m0, ← m1, ← m2, ← m3] at prod
  rw [← m0] at p0; rw [← m1] at p1; rw [← m2] at p2; rw [← m3] at p3
  step as ⟨i4, h4, _⟩
  step as ⟨i7, h7, _⟩
  rw [Nat.shiftRight_eq_div_pow] at h4
  rw [Nat.shiftLeft_eq, size128', Nat.mod_eq_of_lt (by omega)] at h7
  have s1 := wadd (x := x1) (y := x2) (by omega)
  have s2 := wadd (x := i4) (y := core.num.U128.wrapping_add x1 x2) (by omega)
  have s3 := wadd (x := core.num.U128.wrapping_add i4 (core.num.U128.wrapping_add x1 x2)) (y := i7) (by omega)
  rw [s2, s1] at s3
  generalize core.num.U128.wrapping_add (core.num.U128.wrapping_add i4 _) i7 = high at s3 ⊢
  step as ⟨i11, h11, _⟩
  step as ⟨i12, h12, _⟩
  rw [Nat.shiftRight_eq_div_pow] at h12
  rw [and_low (k := 16) rfl, Nat.shiftLeft_eq, size128', Nat.mod_eq_of_lt (by omega)] at h11
  have o := or_high (k := 64) (x := UScalar.cast .U128 (UScalar.cast .U64 low)) (by rw [c]; omega) h11
  have m4 : (core.num.U128.wrapping_mul i12 93#u128).val = i12.val * 93 := wmul (by show _ * 93 < _; omega)
  rw [c] at o
  rw [wadd (by rw [o, m4]; omega), o, m4]
  refine ⟨by omega, ?_⟩
  rw [← Nat.cast_mul, show a.val * b.val = low.val % 2 ^ 64 + high.val % 2 ^ 16 * 2 ^ 64 + i12.val * 93 + i12.val * p by rw [p_val]; omega]
  simp

end Refine.PingoHelped.Dealt
