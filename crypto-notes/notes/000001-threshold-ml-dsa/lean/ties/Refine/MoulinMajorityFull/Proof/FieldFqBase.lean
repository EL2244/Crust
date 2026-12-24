import Refine.MoulinMajorityFull.Proof.FieldNat
import Refine.MoulinMajorityFull.Proof.FieldRead
import Rust.MoulinMajorityFull.Funs.Field
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Common
open moulin_majority_full.field
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

theorem fq_if_negative_small (x m : U64) (hx : x.val < 2 ^ 62) : field.if_negative x m ⦃ r => r.val = 0 ⦄ := by
  unfold field.if_negative
  step*
  have h0 : i.val = 0 := by rw [i_post, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hx
  have hi : i = 0#u64 := UScalar.eq_of_val_eq (by simpa using h0)
  have hz : i1 = 0#u64 := by rw [i1_post, hi]; rfl
  rw [hz]
  simp
theorem fq_if_negative_neg (x m : U64) (hx : 2 ^ 64 - 2 ^ 62 ≤ x.val) (hm : m.val = 8380417) :
    field.if_negative x m ⦃ r => r.val = 8380417 ⦄ := by
  have em : m = 8380417#u64 := UScalar.eq_of_val_eq (by simpa using hm)
  subst em
  unfold field.if_negative
  step*
  have h3 : i.val = 3 := by
    rw [i_post, Nat.shiftRight_eq_div_pow]
    have hb : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
    omega
  have hi : i = 3#u64 := UScalar.eq_of_val_eq (by simpa using h3)
  have hz : i1 = 18446744073709551613#u64 := by rw [i1_post, hi]; rfl
  rw [hz]
  rfl

theorem fq_lift_spec (x : U64) (z : ℤ) (hz1 : -8380417 ≤ z) (hz2 : z < 8380417) (hx : (x.val : ℤ) = z % 2 ^ 64) :
    plus_q_if_negative x ⦃ r => r.val < 8380417 ∧ (r.val : ℤ) = z % 8380417 ⦄ := by
  have hb : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  unfold plus_q_if_negative
  step as ⟨i, hi⟩
  have hiv : i.val = 8380417 := by rw [hi]; unfold field.Q; rfl
  by_cases h : 0 ≤ z
  · have hx' : x.val = z.toNat := by omega
    have hn := fq_if_negative_small x i (by omega)
    step*
    have e2 : i2.val = (x.val + i1.val) % 2 ^ 64 := by rw [i2_post]; simp [core.num.U64.wrapping_add_val_eq, U64.size, U64.numBits]
    have e3 : i3.val = i2.val % 2 ^ 32 := by rw [i3_post, UScalar.cast_val_eq]; rfl
    omega
  · have hx' : (x.val : ℤ) = z + 2 ^ 64 := by omega
    have hn := fq_if_negative_neg x i (by omega) hiv
    step*
    have e2 : i2.val = (x.val + i1.val) % 2 ^ 64 := by rw [i2_post]; simp [core.num.U64.wrapping_add_val_eq, U64.size, U64.numBits]
    have e3 : i3.val = i2.val % 2 ^ 32 := by rw [i3_post, UScalar.cast_val_eq]; rfl
    omega

theorem fqOf_of_int {r : U32} {z : ℤ} (h : (r.val : ℤ) = z % 8380417) : fqOf r = (z : Common.Fq) := by
  unfold fqOf
  rw [← Int.cast_natCast, h]
  exact ZMod.intCast_mod z 8380417

theorem fq_add_spec' (a b : field.Fq) (ha : FqOk a) (hb : FqOk b) :
    field.Fq.Insts.CoreOpsArithAddFqFq.add a b ⦃ r => FqOk r ∧ fqOf r = fqOf a + fqOf b ⦄ := by
  unfold FqOk q at ha hb
  unfold field.Fq.Insts.CoreOpsArithAddFqFq.add
  step*
  have ei : i.val = a.val := by rw [i_post, UScalar.cast_val_eq]; simp; omega
  have ei1 : i1.val = b.val := by rw [i1_post, UScalar.cast_val_eq]; simp; omega
  have e3 : i3.val = 8380417 := by rw [i3_post]; unfold field.Q; rfl
  have e4 : i4.val = (i2.val + (2 ^ 64 - i3.val)) % 2 ^ 64 := by
    rw [i4_post]; simp [core.num.U64.wrapping_sub_val_eq, U64.size, U64.numBits]
  refine spec_mono (fq_lift_spec i4 (a.val + b.val - 8380417) (by omega) (by omega) (by omega)) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [fqOf_of_int h2]
  unfold fqOf
  push_cast
  simp

theorem fq_sub_spec' (a b : field.Fq) (ha : FqOk a) (hb : FqOk b) :
    field.Fq.Insts.CoreOpsArithSubFqFq.sub a b ⦃ r => FqOk r ∧ fqOf r = fqOf a - fqOf b ⦄ := by
  unfold FqOk q at ha hb
  unfold field.Fq.Insts.CoreOpsArithSubFqFq.sub
  step*
  have ei : i.val = a.val := by rw [i_post, UScalar.cast_val_eq]; simp; omega
  have ei1 : i1.val = b.val := by rw [i1_post, UScalar.cast_val_eq]; simp; omega
  have e2 : i2.val = (i.val + (2 ^ 64 - i1.val)) % 2 ^ 64 := by
    rw [i2_post]; simp [core.num.U64.wrapping_sub_val_eq, U64.size, U64.numBits]
  refine spec_mono (fq_lift_spec i2 (a.val - b.val) (by omega) (by omega) (by omega)) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [fqOf_of_int h2]
  unfold fqOf
  push_cast
  rfl

theorem fq_neg_spec' (a : field.Fq) (ha : FqOk a) :
    field.Fq.Insts.CoreOpsArithNegFq.neg a ⦃ r => FqOk r ∧ fqOf r = - fqOf a ⦄ := by
  unfold field.Fq.Insts.CoreOpsArithNegFq.neg
  have h0 : FqOk field.Fq.ZERO := by unfold field.Fq.ZERO FqOk; decide
  refine spec_mono (fq_sub_spec' _ a h0 ha) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2]
  have : fqOf field.Fq.ZERO = 0 := by unfold field.Fq.ZERO fqOf; simp
  rw [this, zero_sub]

theorem fq_wrap_sub {v : ℕ} (_hv : v < 2 * 8380417) :
    (((v + (2 ^ 64 - 8380417)) % 2 ^ 64 : ℕ) : ℤ) = ((v : ℤ) - 8380417) % 2 ^ 64 := by
  omega

theorem fq_reduce_spec' (x : U64) : field.Fq.reduce x ⦃ r => FqOk r ∧ fqOf r = (x.val : Common.Fq) ⦄ := by
  have hb : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  have eQ : (UScalar.cast .U64 field.Q).val = 8380417 := by unfold field.Q; rfl
  unfold field.Fq.reduce
  step as ⟨i, hi⟩
  have ei : i.val = x.val := by rw [hi, UScalar.cast_val_eq]; simp; omega
  step as ⟨i1, hi1⟩
  have ei1 : i1.val = 8380417 := by rw [hi1]; exact eQ
  step as ⟨i2, hi2⟩
  have ei2 : i2.val = 2201172575745 := by rw [hi2, ei1]; rfl
  step as ⟨i3, hi3⟩
  have ei3 : i3.val = 2201172575745 := by rw [hi3, UScalar.cast_val_eq, ei2]; rfl
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  obtain ⟨a1, a2⟩ := fq_estimate hb (k := i5.val) (by rw [hi5, hi4, ei, ei3, Nat.shiftRight_eq_div_pow])
  have b5 : i5.val < 2 ^ 64 := by omega
  step as ⟨k, hk⟩
  have ek : k.val = i5.val := by rw [hk, UScalar.cast_val_eq]; simp; omega
  step as ⟨i6, hi6⟩
  have ei6 : i6.val = 8380417 := by rw [hi6]; exact eQ
  step as ⟨i7, hi7⟩
  have hi7' : i7.val = i5.val * 8380417 := by
    have : i7.val = (k.val * i6.val) % 2 ^ 64 := by
      rw [hi7]; simp [core.num.U64.wrapping_mul_val_eq, U64.size, U64.numBits]
    rw [this, ek, ei6]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i8, hi8⟩
  have e8 : i8.val = (x.val + (2 ^ 64 - i7.val)) % 2 ^ 64 := by
    rw [hi8]; simp [core.num.U64.wrapping_sub_val_eq, U64.size, U64.numBits]
  step as ⟨i9, hi9⟩
  have ei9 : i9.val = 8380417 := by rw [hi9]; exact eQ
  step as ⟨i10, hi10⟩
  have e10 : i10.val = (i8.val + (2 ^ 64 - i9.val)) % 2 ^ 64 := by
    rw [hi10]; simp [core.num.U64.wrapping_sub_val_eq, U64.size, U64.numBits]
  have hi8' : i8.val + i5.val * 8380417 = x.val := by omega
  have hlt : i8.val < 2 * 8380417 := by omega
  have e10' : (i10.val : ℤ) = ((i8.val : ℤ) - 8380417) % 2 ^ 64 := by rw [e10, ei9]; exact fq_wrap_sub hlt
  clear e10 hi10 hi9 hi8 hi7 hi6 hk hi5 hi4 hi3 hi2 hi1 hi
  refine spec_mono (fq_lift_spec i10 ((i8.val : ℤ) - 8380417) (by omega) (by omega) e10') ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have h3 : (r.val : ℤ) = (x.val : ℤ) % 8380417 := by omega
  rw [fqOf_of_int h3, Int.cast_natCast]
end Refine.MoulinMajorityFull
