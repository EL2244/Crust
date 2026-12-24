import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Field.MathReduce
import Rust.Std.Spec
/-! # Facts on words and casts that all builds use -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Refine.Aggregate Refine.Aggregate.Math.Field

theorem cast128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have hx := x.hBounds
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq] at *
  exact Nat.mod_eq_of_lt (by omega)
theorem cast64_val (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.U64_numBits_eq]
theorem not15_val : (~~~15#u64 : U64).val = 0xfffffffffffffff0 := by decide
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem softW_val : (22685491128062564230891640495451214097#u128 : U128).val = softW := by rfl
theorem wrapping_mul128 (x y : U128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val % 2 ^ 128 := by
  rw [core.num.U128.wrapping_mul_val_eq, ← size128]; simp
theorem toK_xor (a b : U64) : toK (a ^^^ b) = toK a + toK b := by rw [toK, UScalar.val_xor, word_xor]; rfl
theorem toK_zero : toK 0#u64 = 0 := word_zero
theorem toK_one : toK 1#u64 = 1 := word_one
theorem index_eq {T : Type} [Inhabited T] {n : Usize} (a : Array T n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = ok a.val[i.val]! := by
  obtain ⟨x, hx, rfl⟩ := WP.spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  rw [hx, getElem!_pos]
theorem one_shl (k : Usize) (h : k.val ≤ 31) : (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ k.val ⦄ := by
  have : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr⟩
  have h2 : 2 ^ k.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) h
  have h3 : 2 ^ 32 ≤ Usize.size := by
    simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp [*]
  rw [hr, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by omega)]

end Refine.Flat
