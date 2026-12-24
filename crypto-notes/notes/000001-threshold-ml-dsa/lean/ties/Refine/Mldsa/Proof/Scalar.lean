import Refine.Mldsa.Abs
import Rust.Std.Spec
/-! # Arithmetic on single coefficients -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust
open Rust.Scalar

theorem q_val : q = 8380417 := rfl
theorem Q_val : ring.Q.val = 8380417 := by unfold ring.Q; rfl
theorem size32 : UScalar.size .U32 = 4294967296 := by rw [size_eq]; rfl
theorem size64 : UScalar.size .U64 = 18446744073709551616 := by rw [size_eq]; rfl

/-- The mask is all ones when the top bit of x is set. -/
@[step] theorem sign_mask_spec (x : U32) : ring.sign_mask x ⦃ r => Mask r (2 ^ 31 ≤ x.val) ⦄ := by
  unfold ring.sign_mask
  step as ⟨i, ei, _⟩
  simp only [core.num.U32.wrapping_sub]
  refine mask_of_neg rfl ?_
  have := x.hBounds
  rw [ei, Nat.shiftRight_eq_div_pow]
  simp only [UScalarTy.numBits] at *
  split_ifs <;> simp <;> omega

/-- A wrapped word d plus q if its top bit is set. -/
theorem fix_sign (d : U32) :
    (do let i ← ring.sign_mask d
        ok (core.num.U32.wrapping_add d (ring.Q &&& i))) ⦃ r => r.val = if 2 ^ 31 ≤ d.val then (d.val + 8380417) % 2 ^ 32 else d.val ⦄ := by
  step as ⟨m, hm⟩
  simp only [core.num.U32.wrapping_add]
  rw [UScalar.wrapping_add_val_eq, hm.and_right, Q_val, size32]
  have := d.hBounds
  simp only [UScalarTy.numBits] at this
  split_ifs <;> omega

@[step] theorem reduce_once_spec (x : U32) (h : x.val < 2 * q) : ring.reduce_once x ⦃ r => r.val = x.val % q ⦄ := by
  unfold ring.reduce_once
  simp only [lift, bind_tc_ok]
  refine spec_mono (fix_sign _) fun r hr => ?_
  rw [hr]
  simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, Q_val, size32, q_val] at *
  split_ifs <;> omega

/-- Barrett's estimate of x / q is short by at most 1. -/
theorem barrett (x : ℕ) (hx : x < 2 ^ 52) :
    x / 2 ^ 22 * 8396807 / 2 ^ 24 * 8380417 ≤ x ∧ x < x / 2 ^ 22 * 8396807 / 2 ^ 24 * 8380417 + 2 * 8380417 := by
  omega

@[step] theorem reduce_spec (x : U64) (h : x.val < 2 ^ 52) : ring.reduce x ⦃ r => r.val = x.val % q ⦄ := by
  unfold ring.reduce
  obtain ⟨lo, hi⟩ := barrett _ h
  step as ⟨i, ei, _⟩
  simp only [lift, bind_tc_ok]
  step as ⟨t, et, _⟩
  have ei' : i.val = x.val / 2 ^ 22 := by rw [ei, Nat.shiftRight_eq_div_pow]
  have et' : t.val = x.val / 2 ^ 22 * 8396807 / 2 ^ 24 := by
    rw [et, Nat.shiftRight_eq_div_pow]
    simp only [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, size64, ei']
    rw [Nat.mod_eq_of_lt (by simp; omega)]; rfl
  have ec : (UScalar.cast .U64 ring.Q).val = 8380417 := by simp [UScalar.cast_val_eq, Q_val]
  have em : (core.num.U64.wrapping_mul t (UScalar.cast .U64 ring.Q)).val = t.val * 8380417 := by
    simp only [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, size64, ec]; omega
  have es : (core.num.U64.wrapping_sub x (core.num.U64.wrapping_mul t (UScalar.cast .U64 ring.Q))).val =
      x.val - t.val * 8380417 := by
    rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, em, size64]; omega
  have ey : (UScalar.cast .U32 (core.num.U64.wrapping_sub x (core.num.U64.wrapping_mul t (UScalar.cast .U64 ring.Q)))).val =
      x.val - t.val * 8380417 := by
    rw [UScalar.cast_val_eq, es]; simp only [UScalarTy.numBits]; omega
  refine spec_mono (reduce_once_spec _ (by rw [ey, q_val]; omega)) fun r hr => ?_
  rw [hr, ey, q_val]; omega

@[step] theorem reduce_signed_spec (x : I64) (h : x.val.natAbs < 2 ^ 50) :
    ring.reduce_signed x ⦃ r => (r.val : ℤ) = x.val % q ⦄ := by
  unfold ring.reduce_signed
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei, _⟩
  have hQ : (UScalar.hcast .I64 ring.Q).val = 8380417 := by
    simp only [ring.Q, UScalar.hcast_val_eq, UScalar.ofNatCore_val_eq, Nat.cast_ofNat, IScalarTy.I64_numBits_eq,
      Nat.reducePow, Int.reduceBmod]
  have e1 : i.val = 8380417 * 2 ^ 28 := by rw [ei, hQ, Int.shiftLeft_eq]; first | decide | simp [I64.size, I64.numBits, Int.bmod_def]
  have e2 : ((IScalar.hcast .U64 (core.num.I64.wrapping_add x i)).val : ℤ) = x.val + 8380417 * 2 ^ 28 := by
    simp only [core.num.I64.wrapping_add, IScalar.hcast_val_eq, IScalar.wrapping_add_val_eq, e1, Int.bmod_def,
      IScalarTy.I64_numBits_eq, UScalarTy.U64_numBits_eq]
    split_ifs <;> omega
  refine spec_mono (reduce_spec _ (by omega)) fun r hr => ?_
  rw [hr, Int.natCast_mod, e2, q_val]; omega
@[step] theorem from_signed_spec (x : I32) (h : x.val.natAbs < q) : ring.from_signed x ⦃ r => (r.val : ℤ) = x.val % q ⦄ := by
  unfold ring.from_signed
  simp only [lift, bind_tc_ok]
  refine spec_mono (fix_sign _) fun r hr => ?_
  have ey : ((IScalar.hcast .U32 x).val : ℤ) = x.val % 2 ^ 32 := by
    rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  rw [q_val] at h ⊢; rw [hr]; split_ifs <;> omega
@[step] theorem centre_spec (x : U32) (h : x.val < q) : ring.centre x ⦃ r => r.val = modpm x.val q ⦄ := by
  unfold ring.centre
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  have hx := x.hBounds
  simp only [core.num.I32.wrapping_sub, IScalar.wrapping_sub_val_eq, UScalar.hcast_val_eq, hm.and_right,
    core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, Q_val, size32, modpm, Int.bmod_def, UScalar.ofNatCore_val_eq,
    IScalarTy.I32_numBits_eq, UScalarTy.numBits] at *
  rw [q_val] at h ⊢
  split_ifs <;> omega
@[step] theorem add_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    ring.add a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val + b.val ⦄ := by
  unfold ring.add
  simp only [lift, bind_tc_ok]
  have e : (core.num.U32.wrapping_add a b).val = a.val + b.val := by
    simp only [core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, size32, q_val] at *; omega
  refine spec_mono (reduce_once_spec _ (by omega)) fun r hr => ?_
  rw [hr, e]
  exact ⟨Nat.mod_lt _ (by decide), by simp⟩
@[step] theorem sub_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    ring.sub a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val - b.val ⦄ := by
  unfold ring.sub
  simp only [lift, bind_tc_ok]
  refine spec_mono (fix_sign _) fun r hr => ?_
  have e : r.val = (a.val + q - b.val) % q := by
    rw [hr]
    simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, size32, q_val] at *
    split_ifs <;> omega
  rw [e]
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
  simp
@[step] theorem mul_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) :
    ring.mul a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val * b.val ⦄ := by
  unfold ring.mul
  simp only [lift, bind_tc_ok]
  have hx : a.val * b.val < 2 ^ 46 :=
    calc a.val * b.val < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul'' (by rw [q_val] at ha; omega) (by rw [q_val] at hb; omega)
      _ = 2 ^ 46 := by norm_num
  have e : (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    have ea : (UScalar.cast .U64 a).val = a.val := by simp
    have eb : (UScalar.cast .U64 b).val = b.val := by simp
    rw [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, ea, eb, size64]; omega
  refine spec_mono (reduce_spec _ (by omega)) fun r hr => ?_
  rw [hr, e]
  exact ⟨Nat.mod_lt _ (by decide), by simp⟩
@[step] theorem larger_spec (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    ring.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold ring.larger
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, hm.and_right, size32]
  split_ifs <;> omega
@[step] theorem size_spec (x : I32) : ring.size x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold ring.size
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, hm.xor_val, hm.val, IScalar.hcast_val_eq, size32,
    UScalarTy.numBits]
  have := x.hBounds
  simp only [IScalarTy.I32_numBits_eq] at this
  norm_num at this
  split_ifs <;> omega

end Refine.Mldsa
