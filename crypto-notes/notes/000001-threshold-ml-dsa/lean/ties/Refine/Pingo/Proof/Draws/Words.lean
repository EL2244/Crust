import Refine.Pingo.Proof.Field.Words
import Refine.Glaze.Proof.Fixed
/-! # Casts and joins of words -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar
namespace Wd
theorem h64 {ty} (x : IScalar ty) : ((IScalar.hcast .U64 x).val : ℤ) = x.val % 2 ^ 64 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
theorem h128 {ty} (x : IScalar ty) : ((IScalar.hcast .U128 x).val : ℤ) = x.val % 2 ^ 128 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
theorem s128 {ty} (x : UScalar ty) : (UScalar.hcast .I128 x).val = Int.bmod x.val (2 ^ 128) := by rw [UScalar.hcast_val_eq]; rfl
theorem s64 {ty} (x : UScalar ty) : (UScalar.hcast .I64 x).val = Int.bmod x.val (2 ^ 64) := by rw [UScalar.hcast_val_eq]; rfl
theorem in128 (x : I128) : -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 := x.hBounds
theorem in64 (x : I64) : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
theorem bmod_of {a z : ℤ} {k : ℕ} (h : a % 2 ^ (k + 1) = z % 2 ^ (k + 1)) (h1 : -2 ^ k ≤ z) (h2 : z < 2 ^ k) :
    Int.bmod a (2 ^ (k + 1)) = z := by
  have e : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 ^ (k + 1) := by push_cast; rfl
  rw [← Int.emod_bmod, e, h, ← e, Int.emod_bmod]
  refine Int.bmod_eq_of_le ?_ ?_ <;> rw [e, pow_succ] <;> omega
theorem ieq {ty} {x y : IScalar ty} (h : x.val = y.val) : x = y := IScalar.eq_of_val_eq h
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
/-- Two words as one. -/
theorem join (h l : U64) (i : U128) (hi : i.val = (UScalar.cast .U128 h).val <<< 64 % U128.size) :
    (i ||| UScalar.cast .U128 l).val = h.val * 2 ^ 64 + l.val := by
  have := Fd.lt64 h; have := Fd.lt64 l
  rw [Fd.c128, Nat.shiftLeft_eq, size128, Nat.mod_eq_of_lt (by omega)] at hi
  rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 64) (v := h.val) (by rw [Fd.c128]; omega) hi, Fd.c128, Nat.add_comm]
theorem wsub128 (x y : U128) : ((core.num.U128.wrapping_sub x y).val : ℤ) = (x.val - y.val) % 2 ^ 128 := by
  have := Glaze.Fx.lt128 x; have := Glaze.Fx.lt128 y
  rw [core.num.U128.wrapping_sub_val_eq, Glaze.Fx.size128]; omega
theorem wadd128 (x y : U128) : ((core.num.U128.wrapping_add x y).val : ℤ) = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq, Glaze.Fx.size128]; omega
theorem wmul128 (x y : U128) : ((core.num.U128.wrapping_mul x y).val : ℤ) = (x.val * y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_mul_val_eq, Glaze.Fx.size128]; push_cast; rfl
theorem wsub64 (x y : U64) : ((core.num.U64.wrapping_sub x y).val : ℤ) = (x.val - y.val) % 2 ^ 64 := by
  have := Fd.lt64 x; have := Fd.lt64 y
  rw [core.num.U64.wrapping_sub_val_eq, size_eq]; show (((_ + (2 ^ 64 - _)) % 2 ^ 64 : ℕ) : ℤ) = _; omega
/-- A shift to the left keeps the low part, and a shift to the right the high part. -/
theorem split {x b : ℕ} (hb : b ≤ 64) : x * 2 ^ b % 2 ^ 64 = x % 2 ^ (64 - b) * 2 ^ b := by
  rw [show 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b by rw [← pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
theorem high_lt {x b : ℕ} (hb : b ≤ 64) (hx : x < 2 ^ 64) : x / 2 ^ (64 - b) < 2 ^ b :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, show 64 - b + b = 64 by omega]; exact hx)
end Wd

end Refine.Pingo
