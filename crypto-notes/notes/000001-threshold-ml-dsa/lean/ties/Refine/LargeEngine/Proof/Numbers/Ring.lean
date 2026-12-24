import Refine.LargeEngine.Statement.Base
import Refine.SeedEngine.Proof.Wire
/-! # The numbers of a ring, masks and inverses of odd words -/
noncomputable section
namespace Refine.LargeEngine.Proof.Numbers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Refine.SeedEngine
open large_engine.base (Ring)

theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := SeedEngine.Proof.Take.usize_max W
open Classical in
theorem ring_eq (a b : Ring) : base.Ring.Insts.CoreCmpPartialEqRing.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [base.Ring.Insts.CoreCmpPartialEqRing.eq, read_discriminant, Ring.read_discriminant]
theorem number_cast (ρ : Ring) : (IScalar.hcast .Usize (read_discriminant ρ : Isize)).val = numberOf ρ := by
  rcases System.Platform.numBits_eq with h | h <;> cases ρ <;> simp [read_discriminant, Ring.read_discriminant, numberOf, h]
theorem bits_spec (ρ : Ring) : base.Ring.bits ρ ⦃ r => r.val = bitsOf ρ ⦄ := by
  have h := number_cast ρ
  unfold base.Ring.bits
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast UScalarTy.Usize (read_discriminant ρ : Isize) = i at h
  cases ρ <;> simp only [numberOf] at h <;> step as ⟨r, hr⟩ <;> simp [hr, h, bitsOf]
theorem planes_spec (ρ : Ring) : base.Ring.planes ρ ⦃ r => r.val = coords ρ ⦄ := by
  cases ρ <;> simp [base.Ring.planes, ring_eq, coords]
theorem lanes_spec (ρ : Ring) : base.Ring.lanes ρ ⦃ r => r.val = lanes ρ ⦄ := by
  cases ρ <;> simp [base.Ring.lanes, ring_eq, lanes]
theorem degree_spec (ρ : Ring) : base.Ring.degree ρ ⦃ r => r.val = degreeOf ρ ⦄ := by
  cases ρ <;> simp [base.Ring.degree, ring_eq, degreeOf, seed_engine.fq.DEGREE]
theorem wider_eq (ρ : Ring) : base.Ring.wider ρ = .ok (match ρ with | .Small => some .Wide | .Wide => some .Huge | _ => none) := by
  have h := number_cast ρ
  unfold base.Ring.wider
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast UScalarTy.Usize (read_discriminant ρ : Isize) = i at h
  cases ρ <;> simp only [numberOf] at h <;> simp [Array.index_usize, h]
theorem bytes_spec (W : Words64) (planes count bits : Usize) (hp : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 40) (hb : bits.val < 2 ^ 7) :
    base.Ring.bytes planes count bits ⦃ r => r.val = planes.val * ((count.val * bits.val + 7) / 8) ⦄ := by
  have := usize_max W
  have h : count.val * bits.val ≤ 2 ^ 40 * 2 ^ 7 := Nat.mul_le_mul hc.le hb.le
  unfold base.Ring.bytes seed_engine.wire.bytes
  step as ⟨a, ha⟩
  step as ⟨b, hb'⟩
  have : planes.val * b.val ≤ 2 ^ 16 * 2 ^ 45 := Nat.mul_le_mul hp.le (by omega)
  step as ⟨c, hc'⟩
  rw [hc', hb', ha]; rfl
theorem mask_spec (bits : Usize) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) : base.mask bits ⦃ r => r.val = 2 ^ bits.val - 1 ⦄ := by
  unfold base.mask
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  have e : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax]
  rw [hr, e]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  simp; omega
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem cast_mul (a b : U64) : ((core.num.U64.wrapping_mul a b).val : ZMod (2 ^ 64)) = a.val * b.val := by
  rw [core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, size64, ZMod.natCast_mod, Nat.cast_mul]
theorem cast_sub (a b : U64) : ((core.num.U64.wrapping_sub a b).val : ZMod (2 ^ 64)) = a.val - b.val := by
  have : b.val < 2 ^ 64 := b.hBounds
  rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, size64, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub this.le, ZMod.natCast_self]
  ring
theorem odd_inverse_spec (a : U64) : base.odd_inverse a ⦃ r => Odd a.val → a.val * r.val % 2 ^ 64 = 1 ⦄ := by
  unfold base.odd_inverse base.odd_inverse_loop
  refine index_loop _ (fun k (w : U64) => (1 - a.val * w.val : ZMod (2 ^ 64)) = (1 - a.val * a.val) ^ 2 ^ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w _ e h3
    simp only [base.odd_inverse_loop.body, e, lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [pow_succ 2 i.val, pow_mul, ← h3, cast_mul, cast_sub, cast_mul, show ((2#u64 : U64).val : ZMod (2 ^ 64)) = 2 by rfl]
    ring
  · intro it it' w e h3
    replace h3 : (1 - a.val * w.val : ZMod (2 ^ 64)) = (1 - a.val * a.val) ^ 2 ^ 5 := h3
    simp only [base.odd_inverse_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨w, rfl, ?_⟩
    rintro ⟨m, hm⟩
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self m
    have e : (1 - a.val * a.val : ZMod (2 ^ 64)) = 8 * -c := by
      have := congrArg (Nat.cast : ℕ → ZMod (2 ^ 64)) hc
      push_cast at this
      rw [hm]; push_cast
      linear_combination -4 * this
    have z : (8 : ZMod (2 ^ 64)) ^ 2 ^ 5 = 0 := by decide +kernel
    rw [e, mul_pow, z, zero_mul, sub_eq_zero] at h3
    have := (ZMod.natCast_eq_natCast_iff' 1 (a.val * w.val) (2 ^ 64)).1 (by push_cast; exact h3)
    rw [← this]; norm_num

end Refine.LargeEngine.Proof.Numbers
