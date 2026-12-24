import Refine.GlazeProof.Statement.Base
import Rust.GlazeProof.Funs.Field
import Rust.Std.Spec
/-! # The field of scores: each call of field.rs computes in ZMod P -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_proof

theorem P_val : field.P.val = 16476570255361 := by simp [field.P]
theorem P_eq : Moulin.P = 16476570255361 := rfl
theorem R_ne : (2 : F) ^ 64 ≠ 0 := pow_ne_zero _ (by decide)
theorem fp_mul_R (x : field.Fp) : fp x * 2 ^ 64 = (x.val : F) := div_mul_cancel₀ _ R_ne
theorem fp_of {x : field.Fp} {y : F} (h : (x.val : F) = y * 2 ^ 64) : fp x = y := by
  rw [fp, h, mul_div_cancel_right₀ _ R_ne]

theorem zero_canon : Canon field.Fp.ZERO := by simp [Canon, field.Fp.ZERO]
theorem zero_fp : fp field.Fp.ZERO = 0 := by simp [fp, field.Fp.ZERO]
theorem one_canon : Canon field.Fp.ONE := by simp [Canon, field.Fp.ONE, P_eq]
theorem one_fp : fp field.Fp.ONE = 1 := by
  refine fp_of ?_
  have : field.Fp.ONE.val = 4406634015402 := by simp [field.Fp.ONE]
  rw [this, one_mul]
  decide +kernel
/-- Words below P are equal exactly if their elements are. -/
theorem fp_inj {a b : field.Fp} (ha : Canon a) (hb : Canon b) : fp a = fp b ↔ a = b := by
  refine ⟨fun h => UScalar.eq_of_val_eq ?_, fun h => h ▸ rfl⟩
  have : (a.val : F) = b.val := by rw [← fp_mul_R, ← fp_mul_R, h]
  have := congrArg ZMod.val this
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

@[step] theorem p_if_spec (b : Bool) : field.p_if b ⦃ r => r.val = if b then 16476570255361 else 0 ⦄ := by
  unfold field.p_if
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  have : Mask m (b = true) := by
    rw [hm]; refine mask_of_neg rfl ?_
    rw [hi]; cases b <;> rfl
  rw [← P_val]; exact this.and_right _

theorem over_sub (x y : U64) : (core.num.U64.overflowing_sub x y).1.val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 ∧
    (core.num.U64.overflowing_sub x y).2 = decide (x.val < y.val) := by
  refine ⟨?_, rfl⟩
  show (x.bv - y.bv).toNat = _
  rw [BitVec.toNat_sub, Nat.add_comm]; rfl

@[step] theorem reduce_once_spec (u : U64) (h : u.val < 2 * 16476570255361) :
    field.reduce_once u ⦃ r => r.val = u.val % 16476570255361 ⦄ := by
  unfold field.reduce_once
  obtain ⟨e1, e2⟩ := over_sub u field.P
  rw [P_val] at e1 e2
  generalize core.num.U64.overflowing_sub u field.P = p at e1 e2
  obtain ⟨t, b⟩ := p
  dsimp only at e1 e2
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [core.num.U64.wrapping_add_val_eq, size_eq, hi, e1, e2]
  show (_ + _) % 2 ^ 64 = _
  by_cases c : u.val < 16476570255361 <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega

theorem redc_math (t m : ℕ) (ht : t < 2 ^ 64 * 16476570255361) (hm : m = t % 2 ^ 64 * 15445389008143515647 % 2 ^ 64) :
    (t + m * 16476570255361) % 2 ^ 64 = 0 ∧ (t + m * 16476570255361) / 2 ^ 64 < 2 * 16476570255361 := by
  constructor
  · have : (t + m * 16476570255361) ≡ t + t * (15445389008143515647 * 16476570255361) [MOD 2 ^ 64] := by
      refine Nat.ModEq.add_left _ ?_
      rw [← mul_assoc, hm]
      exact ((Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)).mul_right _
    rw [this, show t + t * (15445389008143515647 * 16476570255361) = 2 ^ 64 * (13795769925423 * t) by omega]
    exact Nat.mul_mod_right _ _
  · have : m < 2 ^ 64 := hm ▸ Nat.mod_lt _ (by norm_num)
    omega

@[step] theorem redc_spec (t : U128) (h : t.val < 2 ^ 64 * 16476570255361) :
    field.redc t ⦃ r => Canon r ∧ (r.val : F) * 2 ^ 64 = (t.val : F) ⦄ := by
  unfold field.redc
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have vm : m.val = t.val % 2 ^ 64 * 15445389008143515647 % 2 ^ 64 := by
    rw [hm, core.num.U64.wrapping_mul_val_eq, size_eq, hi, UScalar.cast_val_eq]; simp [field.NEG_P_INV]
  have v1 : i1.val = m.val := by rw [hi1]; simp
  have v2 : i2.val = 16476570255361 := by rw [hi2, UScalar.cast_val_eq, P_val]; rfl
  have hm64 : m.val < 2 ^ 64 := m.hBounds
  obtain ⟨a, b⟩ := redc_math t.val m.val h vm
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have v4 : i4.val = t.val + m.val * 16476570255361 := by
    rw [hi4, core.num.U128.wrapping_add_val_eq, size_eq, hi3, v1, v2]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have v6 : i6.val = (t.val + m.val * 16476570255361) / 2 ^ 64 := by
    rw [hi6, UScalar.cast_val_eq, hi5, v4, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  step as ⟨r, hr⟩
  refine ⟨by rw [Canon, hr]; exact Nat.mod_lt _ (by norm_num), ?_⟩
  have e : i6.val * 2 ^ 64 = t.val + m.val * Moulin.P := by rw [P_eq]; omega
  have := congrArg (Nat.cast : ℕ → F) e
  rw [hr, ← P_eq, ZMod.natCast_mod]
  push_cast at this ⊢
  rw [this]; ring

theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
theorem R2_val : ((field.R2.val : ℕ) : F) = 2 ^ 64 * 2 ^ 64 := by
  have : field.R2.val = 4702848617921 := by simp [field.R2]
  rw [this]; decide +kernel

@[step] theorem new_spec (x : U64) : field.Fp.new x ⦃ r => Canon r ∧ fp r = (x.val : F) ⦄ := by
  unfold field.Fp.new
  have hx : x.val < 2 ^ 64 := x.hBounds
  have h2 : field.R2.val = 4702848617921 := by simp [field.R2]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v : i.val = x.val := hi ▸ cast128 x
  have v1 : i1.val = field.R2.val := hi1 ▸ cast128 _
  step as ⟨i2, hi2⟩
  step as ⟨r, c, hr⟩
  refine ⟨c, fp_of (mul_right_cancel₀ R_ne ?_)⟩
  rw [hr, hi2, v, v1, Nat.cast_mul, R2_val]; ring

@[step] theorem from_i64_spec (x : I64) (h : |x.val| < 2 ^ 62) :
    field.Fp.from_i64 x ⦃ r => Canon r ∧ fp r = (x.val : F) ⦄ := by
  unfold field.Fp.from_i64
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v : i.val = x.val := by rw [hi]; simp
  have v1 : i1.val = 16476570255361 := by rw [hi1, UScalar.hcast_val_eq, P_val]; rfl
  step as ⟨i2, hi2⟩
  have v2 : i2.val = 16476570255361 * 2 ^ 19 := by rw [hi2, v1]; simp only [I128.size, I128.numBits]; decide +kernel
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have v4 : (i4.val : ℤ) = x.val + 16476570255361 * 2 ^ 19 := by
    rw [hi4, IScalar.hcast_val_eq, hi3, v, v2]
    show (((_ : ℤ) % 2 ^ 64).toNat : ℤ) = _
    omega
  step as ⟨r, c, hr⟩
  refine ⟨c, ?_⟩
  rw [hr, ← Int.cast_natCast, v4, Int.cast_add, Int.cast_mul]
  have : ((16476570255361 : ℤ) : F) = 0 := by decide +kernel
  rw [this, zero_mul, add_zero]

@[step] theorem from_canonical_spec (x : U64) : field.Fp.from_canonical x ⦃ r =>
    (r.isSome ↔ x.val < Moulin.P) ∧ ∀ y ∈ r, Canon y ∧ fp y = (x.val : F) ⦄ := by
  unfold field.Fp.from_canonical
  have := P_val
  split
  · rename_i c
    step as ⟨f, c1, c2⟩
    refine ⟨by simp [P_eq]; scalar_tac, ?_⟩
    rintro _ ⟨⟩; exact ⟨c1, c2⟩
  · rename_i c
    simp only [spec_ok]
    exact ⟨by simp [P_eq]; scalar_tac, nofun⟩

@[step] theorem to_u64_spec (x : field.Fp) (h : Canon x) : field.Fp.to_u64 x ⦃ r => r.val = (fp x).val ⦄ := by
  unfold field.Fp.to_u64
  have h' : x.val < 16476570255361 := h
  step as ⟨i, hi⟩
  have v : i.val = x.val := hi ▸ cast128 x
  step as ⟨r, c, hr⟩
  have : fp x = (r.val : F) := fp_of (by rw [hr, v])
  rw [this, ZMod.val_cast_of_lt c]

@[step] theorem to_bytes_spec (x : field.Fp) (h : Canon x) :
    field.Fp.to_bytes x ⦃ r => bytes r.val = le 8 (fp x).val ⦄ := by
  unfold field.Fp.to_bytes
  step as ⟨i, hi⟩
  rw [u64_to_le, hi]

@[step] theorem add_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => Canon r ∧ fp r = fp a + fp b ⦄ := by
  unfold field.Fp.Insts.CoreOpsArithAddFpFp.add
  have ha' : a.val < 16476570255361 := ha
  have hb' : b.val < 16476570255361 := hb
  step as ⟨i, hi⟩
  have v : i.val = a.val + b.val := by
    rw [hi, core.num.U64.wrapping_add_val_eq, size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  step as ⟨r, hr⟩
  refine ⟨by rw [Canon, hr]; exact Nat.mod_lt _ (by norm_num), fp_of ?_⟩
  rw [hr, ← P_eq, ZMod.natCast_mod, v, Nat.cast_add, add_mul, fp_mul_R, fp_mul_R]

@[step] theorem sub_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => Canon r ∧ fp r = fp a - fp b ⦄ := by
  unfold field.Fp.Insts.CoreOpsArithSubFpFp.sub
  have ha' : a.val < 16476570255361 := ha
  have hb' : b.val < 16476570255361 := hb
  obtain ⟨e1, e2⟩ := over_sub a b
  generalize core.num.U64.overflowing_sub a b = p at e1 e2
  obtain ⟨t, c⟩ := p
  dsimp only at e1 e2
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have v : (core.num.U64.wrapping_add t i).val + b.val = a.val + if a.val < b.val then 16476570255361 else 0 := by
    rw [core.num.U64.wrapping_add_val_eq, size_eq, hi, e1, e2]
    show (_ + _) % 2 ^ 64 + _ = _
    by_cases c : a.val < b.val <;>
      simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega
  generalize core.num.U64.wrapping_add t i = r at v
  refine ⟨by show r.val < 16476570255361; split at v <;> omega, fp_of ?_⟩
  have := congrArg (Nat.cast : ℕ → F) v
  rw [Nat.cast_add, Nat.cast_add, show ((if a.val < b.val then 16476570255361 else 0 : ℕ) : F) = 0 by
    split
    · exact ZMod.natCast_self _
    · exact Nat.cast_zero] at this
  rw [sub_mul, fp_mul_R, fp_mul_R]
  linear_combination this

@[step] theorem neg_spec (a : field.Fp) (ha : Canon a) :
    field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => Canon r ∧ fp r = - fp a ⦄ := by
  unfold field.Fp.Insts.CoreOpsArithNegFp.neg
  simpa [zero_fp] using sub_spec _ a zero_canon ha

@[step] theorem mul_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => Canon r ∧ fp r = fp a * fp b ⦄ := by
  unfold field.Fp.Insts.CoreOpsArithMulFpFp.mul
  have ha' : a.val < 16476570255361 := ha
  have hb' : b.val < 16476570255361 := hb
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have v : i.val = a.val := hi ▸ cast128 a
  have v1 : i1.val = b.val := hi1 ▸ cast128 b
  have m : i.val * i1.val < 2 ^ 64 * 16476570255361 := by
    rw [v, v1]; exact Nat.mul_lt_mul'' (by omega) hb'
  step as ⟨i2, hi2⟩
  step as ⟨r, c, hr⟩
  refine ⟨c, fp_of (mul_right_cancel₀ R_ne ?_)⟩
  rw [hr, hi2, v, v1, Nat.cast_mul, ← fp_mul_R, ← fp_mul_R]; ring

@[step] theorem add_assign_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign a b ⦃ r => Canon r ∧ fp r = fp a + fp b ⦄ := add_spec a b ha hb
@[step] theorem sub_assign_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign a b ⦃ r => Canon r ∧ fp r = fp a - fp b ⦄ := sub_spec a b ha hb
@[step] theorem mul_assign_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign a b ⦃ r => Canon r ∧ fp r = fp a * fp b ⦄ := mul_spec a b ha hb
@[step] theorem eq_spec (a b : field.Fp) (ha : Canon a) (hb : Canon b) :
    field.Fp.Insts.CoreCmpPartialEqFp.eq a b ⦃ r => r = true ↔ fp a = fp b ⦄ := by
  simp [field.Fp.Insts.CoreCmpPartialEqFp.eq, fp_inj ha hb]

theorem pow_loop_spec (e : U64) (base acc : field.Fp) (hb : Canon base) (ha : Canon acc) :
    field.Fp.pow_loop e base acc ⦃ r => Canon r ∧ fp r = fp acc * fp base ^ e.val ⦄ := by
  unfold field.Fp.pow_loop
  apply loop.spec_decr_nat (fun q => q.1.val)
    (fun q => Canon q.2.1 ∧ Canon q.2.2 ∧ fp q.2.2 * fp q.2.1 ^ q.1.val = fp acc * fp base ^ e.val)
  · rintro ⟨n, b, a⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold field.Fp.pow_loop.body
    split
    · rename_i hn
      have hn' : 0 < n.val := by simpa using hn
      step as ⟨i, hi⟩
      have vi : i.val = n.val % 2 := by rw [hi, UScalar.val_and]; exact Nat.and_one_is_mod _
      have hd := Nat.div_add_mod n.val 2
      have step1 : (if i = 1#u64 then field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign a b else ok a) ⦃ r =>
          Canon r ∧ fp r = fp a * fp b ^ (n.val % 2) ⦄ := by
        split
        · rename_i c
          have : n.val % 2 = 1 := by rw [← vi, c]; rfl
          simpa [this] using mul_assign_spec a b h2 h1
        · rename_i c
          have : n.val % 2 = 0 := by
            have : i.val ≠ 1 := fun e => c (UScalar.eq_of_val_eq e)
            omega
          simp [this, h2]
      step with step1 as ⟨a1, p1, p2⟩
      step as ⟨b1, q1, q2⟩
      step as ⟨n1, m1⟩
      rw [Nat.shiftRight_eq_div_pow, pow_one] at m1
      refine ⟨q1, p1, ?_, by omega⟩
      rw [p2, q2, m1, ← h3, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, Nat.add_comm, hd]
    · rename_i hn
      have : n.val = 0 := by simpa using hn
      simp only [spec_ok]
      exact ⟨h2, by rw [← h3, this]; simp⟩
  · exact ⟨hb, ha, rfl⟩

@[step] theorem pow_spec (a : field.Fp) (e : U64) (ha : Canon a) :
    field.Fp.pow a e ⦃ r => Canon r ∧ fp r = fp a ^ e.val ⦄ := by
  simpa [one_fp] using pow_loop_spec e a _ ha one_canon

theorem pow_sub_two (y : F) : y ^ (16476570255361 - 2) = y⁻¹ := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]
    exact ZMod.pow_card_sub_one_eq_one h

@[step] theorem inverse_spec (a : field.Fp) (ha : Canon a) :
    field.Fp.inverse a ⦃ r => Canon r ∧ fp r = (fp a)⁻¹ ⦄ := by
  unfold field.Fp.inverse
  have := P_val
  step as ⟨i, hi⟩
  step as ⟨r, c, hr⟩
  exact ⟨c, by rw [hr, hi, this]; exact pow_sub_two _⟩

theorem quotient_math (x d S : ℕ) (hd : 0 < d) (h : x * d < S) : x * (S / d + 1) / S = x / d := by
  have hS : 0 < S := by omega
  have e1 := Nat.div_add_mod S d
  have e2 := Nat.mod_lt S hd
  have e3 := Nat.div_add_mod x d
  have e4 := Nat.mod_lt x hd
  generalize S / d = m at *
  generalize S % d = e at *
  generalize x / d = q at *
  generalize x % d = r at *
  refine Nat.div_eq_of_lt_le ?_ ?_
  · nlinarith
  · refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    nlinarith

@[step] theorem quotient_spec (x d : U64) (hx : x.val < 2 ^ 63) (hd : 0 < d.val) :
    field.quotient x d ⦃ r => r.val = x.val / d.val ⦄ := by
  unfold field.quotient
  have hd64 : d.val < 2 ^ 64 := d.hBounds
  have l1 : Nat.log 2 d.val < 64 := Nat.log_lt_of_lt_pow (by omega) hd64
  have l2 : 2 ^ Nat.log 2 d.val ≤ d.val := Nat.pow_log_le_self 2 (by omega)
  have l3 : d.val < 2 ^ (Nat.log 2 d.val + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  step as ⟨i, hi⟩
  have v : i.val = 63 - Nat.log 2 d.val := by
    have n : d.bv ≠ 0 := fun e => by
      have : d.val = 0 := congrArg BitVec.toNat e
      omega
    rw [hi, core.num.U64.leading_zeros, BitVec.leadingZeros, if_neg n]
    show (BitVec.ofNat 32 (64 - Nat.log 2 d.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  generalize Nat.log 2 d.val = L at *
  step as ⟨s, hs⟩
  have vs : s.val = 64 + L := by omega
  step as ⟨i1, hi1⟩
  have p : 2 ^ s.val < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have v1 : i1.val = 2 ^ s.val := by
    rw [hi1, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U128.size, U128.numBits] using p)
  step as ⟨i2, hi2⟩
  have v2 : i2.val = d.val := hi2 ▸ cast128 d
  step as ⟨i3, hi3⟩
  have b3 : i3.val ≤ 2 ^ 64 := by
    rw [hi3, v1, v2, vs, pow_add]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ l2)
  step as ⟨m, hm⟩
  step as ⟨i4, hi4⟩
  have v4 : i4.val = x.val := hi4 ▸ cast128 x
  step as ⟨i5, hi5⟩
  have v5 : i5.val = x.val * m.val := by
    rw [hi5, core.num.U128.wrapping_mul_val_eq, size_eq, v4]
    refine Nat.mod_eq_of_lt ?_
    show _ < 2 ^ 128
    calc x.val * m.val ≤ 2 ^ 63 * (2 ^ 64 + 1) := Nat.mul_le_mul hx.le (by omega)
      _ < _ := by norm_num
  step as ⟨i6, hi6⟩
  have q : x.val * m.val / 2 ^ s.val = x.val / d.val := by
    rw [hm, hi3, v1, v2]
    refine quotient_math _ _ _ hd ?_
    rw [vs, show 64 + L = 63 + (L + 1) by omega, pow_add]
    exact Nat.mul_lt_mul'' hx l3
  rw [UScalar.cast_val_eq, hi6, v5, Nat.shiftRight_eq_div_pow, q]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.hBounds)

@[step] theorem negative_spec (x : I64) : field.negative x ⦃ r => r.val = if x.val < 0 then -1 else 0 ⦄ := by
  unfold field.negative
  step as ⟨i, hi⟩
  simp only [core.hint.black_box, spec_ok]
  rw [hi]; exact shr_sign x rfl

/-- centered gives the representative of least size. -/
@[step] theorem centered_spec (x : field.Fp) (h : Canon x) : field.Fp.centered x ⦃ r => r.val = (fp x).valMinAbs ⦄ := by
  unfold field.Fp.centered
  have hP := P_val
  have lt : (fp x).val < 16476570255361 := ZMod.val_lt _
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have vv : v.val = (fp x).val := by
    rw [hv, UScalar.hcast_val_eq, hi]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨i1, hi1⟩
  have v1 : i1.val = 16476570255361 := by rw [hi1, UScalar.hcast_val_eq, hP]; rfl
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have v3 : i3.val = 8238285127680 := by rw [hi3, UScalar.hcast_val_eq, hi2, hP]; rfl
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have v6 : i6.val = if i4.val < 0 then 16476570255361 else 0 := by rw [hi6, (sign_and hi5 i1).2, v1]
  have b6 : 0 ≤ i6.val ∧ i6.val ≤ 16476570255361 := by rw [v6]; split <;> omega
  step as ⟨r, hr⟩
  rw [hr, v6, hi4, v3, vv, ZMod.valMinAbs_def_pos]
  show _ = if _ ≤ 16476570255361 / 2 then _ else _ - ((16476570255361 : ℕ) : ℤ)
  split <;> split <;> omega

/-- root_of_unity gives a power of the crate's root of order 2^17. -/
@[step] theorem root_of_unity_spec (n : Usize) (hn : n.val.isPowerOfTwo) (h : n.val ≤ 2 ^ 17) :
    field.Fp.root_of_unity n ⦃ r => Canon r ∧ fp r = (148483674554 : F) ^ (2 ^ 17 / n.val) ⦄ := by
  unfold field.Fp.root_of_unity
  have t : field.TWO_ADICITY.val = 17 := by simp [field.TWO_ADICITY]
  have n0 : 0 < n.val := Nat.pos_of_isPowerOfTwo hn
  have tb : field.TWO_ADICITY.val < UScalarTy.Usize.numBits := by
    rw [t]; show 17 < System.Platform.numBits
    rcases System.Platform.numBits_eq with e | e <;> omega
  simp only [core.num.Usize.is_power_of_two, bind_tc_ok, hn, decide_true]
  rw [show massert True = ok () by simp [massert], bind_tc_ok]
  step as ⟨i, hi⟩
  have v : i.val = 2 ^ 17 := by
    rw [hi, t]; simp only [Usize.size, Usize.numBits, UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  step
  step as ⟨f, c, hf⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have v2 : i2.val = n.val := by rw [hi2, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  step as ⟨i3, hi3⟩
  step as ⟨r, c', hr⟩
  refine ⟨c', ?_⟩
  have v1 : i1.val = 2 ^ 17 := by rw [hi1, t]; simp [U64.size, U64.numBits]
  rw [hr, hf, hi3, v1, v2]
  simp [field.ROOT_2_17]
/-- The crate's root has order 2^17. -/
theorem root_half : (148483674554 : F) ^ 2 ^ 16 = -1 := by
  show (148483674554 : ZMod 16476570255361) ^ 2 ^ 16 = -1
  reduce_mod_char

/-! ## Lists of elements -/
section
variable {l m : List field.Fp} {x y : List F}
theorem Holds.nil : Holds [] [] := ⟨nofun, rfl⟩
theorem Holds.length (h : Holds l x) : l.length = x.length := by rw [← h.2, List.length_map]
theorem Holds.append (h : Holds l x) (h' : Holds m y) : Holds (l ++ m) (x ++ y) :=
  ⟨fun w hw => (List.mem_append.1 hw).elim (h.1 w) (h'.1 w), by rw [List.map_append, h.2, h'.2]⟩
theorem Holds.single {w : field.Fp} {a : F} (c : Canon w) (e : fp w = a) : Holds [w] [a] :=
  ⟨fun v hv => by rw [List.mem_singleton.1 hv]; exact c, by simp [e]⟩
theorem Holds.push {w : field.Fp} {a : F} (h : Holds l x) (c : Canon w) (e : fp w = a) : Holds (l ++ [w]) (x ++ [a]) :=
  h.append (.single c e)
theorem Holds.canon (h : Holds l x) {i : ℕ} (hi : i < l.length) : Canon l[i] := h.1 _ (List.getElem_mem hi)
theorem Holds.get (h : Holds l x) {i : ℕ} (hi : i < l.length) : fp l[i] = x.getD i 0 := by
  rw [← h.2, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
theorem Holds.canon! (h : Holds l x) {i : ℕ} (hi : i < l.length) : Canon l[i]! := by
  rw [getElem!_pos l i hi]; exact h.canon hi
theorem Holds.get! (h : Holds l x) {i : ℕ} (hi : i < l.length) : fp l[i]! = x.getD i 0 := by
  rw [getElem!_pos l i hi]; exact h.get hi
theorem Holds.set {w : field.Fp} {a : F} (h : Holds l x) (i : ℕ) (c : Canon w) (e : fp w = a) :
    Holds (l.set i w) (x.set i a) :=
  ⟨fun v hv => (List.mem_or_eq_of_mem_set hv).elim (h.1 v) fun q => q ▸ c, by rw [List.map_set, h.2, e]⟩
theorem Holds.replicate {w : field.Fp} {a : F} (n : ℕ) (c : Canon w) (e : fp w = a) :
    Holds (List.replicate n w) (List.replicate n a) :=
  ⟨fun v hv => by rw [List.eq_of_mem_replicate hv]; exact c, by simp [e]⟩
theorem Holds.take (h : Holds l x) (n : ℕ) : Holds (l.take n) (x.take n) :=
  ⟨fun w hw => h.1 w (List.mem_of_mem_take hw), by rw [List.map_take, h.2]⟩
theorem Holds.drop (h : Holds l x) (n : ℕ) : Holds (l.drop n) (x.drop n) :=
  ⟨fun w hw => h.1 w (List.mem_of_mem_drop hw), by rw [List.map_drop, h.2]⟩
theorem Holds.of (c : ∀ w ∈ l, Canon w) : Holds l (l.map fp) := ⟨c, rfl⟩
theorem Holds.of_get (n : l.length = x.length) (h : ∀ i < l.length, Canon l[i]! ∧ fp l[i]! = x.getD i 0) : Holds l x := by
  refine ⟨fun w hw => ?_, List.ext_getElem (by simpa using n) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    simpa [hi] using (h i hi).1
  · have hi : i < l.length := by simpa using h1
    have := (h i hi).2
    rw [getElem!_pos l i hi, List.getD_eq_getElem _ _ h2] at this
    simpa using this
/-- Lists of words below P are equal exactly if their elements are. -/
theorem Holds.inj (h : Holds l x) (h' : Holds m y) : l = m ↔ x = y := by
  refine ⟨fun e => by rw [← h.2, ← h'.2, e], fun e => ?_⟩
  have n : l.length = m.length := by rw [h.length, h'.length, e]
  refine List.ext_getElem n fun i h1 h2 => (fp_inj (h.canon h1) (h'.canon h2)).1 ?_
  rw [h.get h1, h'.get h2, e]
end

/-! ## Many inverses at once -/
/-- The inverses of a list. If it holds zero, all results are zero. -/
def inverses (x : List F) : List F := x.map fun a => if 0 ∈ x then 0 else a⁻¹
theorem inverses_of {x : List F} (h : ∀ a ∈ x, a ≠ 0) : inverses x = x.map (·⁻¹) := by
  have : (0 : F) ∉ x := fun c => h 0 c rfl
  simp [inverses, this]
@[simp] theorem inverses_length (x : List F) : (inverses x).length = x.length := by simp [inverses]

theorem prefix_loop (v : Slice field.Fp) (x : List F) (h : Holds v.val x) (n : Usize) (hn : n.val = v.val.length)
    (p : alloc.vec.Vec field.Fp) (hp : p.val = []) :
    field.batch_inverse_loop0 ⟨0#usize, n⟩ v p field.Fp.ONE ⦃ q a => q.val.length = n.val ∧
      (∀ i < n.val, Canon q.val[i]! ∧ fp q.val[i]! = ∏ j ∈ Finset.range i, x.getD j 0) ∧
      Canon a ∧ fp a = ∏ j ∈ Finset.range n.val, x.getD j 0 ⦄ := by
  unfold field.batch_inverse_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec field.Fp × field.Fp) => s.1.val.length = k ∧
      (∀ i < k, Canon s.1.val[i]! ∧ fp s.1.val[i]! = ∏ j ∈ Finset.range i, x.getD j 0) ∧
      Canon s.2 ∧ fp s.2 = ∏ j ∈ Finset.range k, x.getD j 0) _ _ _ _ (by simp)
    ⟨by simp [hp], by simp, one_canon, by simp [one_fp]⟩ ?_ ?_
  · rintro i it it' ⟨q, a⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [field.batch_inverse_loop0.body, e, bind_tc_ok]
    have := n.hBounds
    step as ⟨q1, hq1⟩
    step as ⟨f, hf⟩
    have hi' : i.val < v.val.length := by omega
    have c : Canon f := hf ▸ h.canon hi'
    step as ⟨a1, c1, e1⟩
    refine ⟨(q1, a1), rfl, by simp [hq1, h1], fun k hk => ?_, c1, ?_⟩
    · dsimp only
      rw [hq1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [show (q.val ++ [a])[k]! = q.val[k]! by simp_lists]; exact h2 k hk
      · rw [show (q.val ++ [a])[i.val]! = a by rw [← h1]; simp]; exact ⟨h3, h4⟩
    · rw [e1, h4, Finset.prod_range_succ, hf, h.get hi']
  · rintro it it' ⟨q, a⟩ e h
    simp only [field.batch_inverse_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem prod_ne {x : List F} (z : (0 : F) ∉ x) {k : ℕ} (hk : k ≤ x.length) : ∏ j ∈ Finset.range k, x.getD j 0 ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j hj c => z (by
    have : j < x.length := by have := Finset.mem_range.1 hj; omega
    rw [← c, List.getD_eq_getElem _ _ this]; exact List.getElem_mem this)

@[step] theorem batch_inverse_spec (v : Slice field.Fp) {x : List F} (h : Holds v.val x) :
    field.batch_inverse v ⦃ r => Holds r.val (inverses x) ⦄ := by
  unfold field.batch_inverse
  have hl := h.length
  dsimp only
  step with prefix_loop v x h v.len (by simp) (alloc.vec.Vec.with_capacity field.Fp v.len) rfl as ⟨q, a, q1, q2, c, ea⟩
  step as ⟨inv, ci, ei⟩
  have hn : v.len.val = x.length := by simp [hl]
  generalize v.len = n at *
  unfold field.batch_inverse_loop1
  refine index_loop _ (fun k (s : Slice field.Fp × field.Fp) => s.1.val.length = n.val ∧
      (∀ i < n.val, Canon s.1.val[i]! ∧
        fp s.1.val[i]! = if i + k < n.val then x.getD i 0 else if 0 ∈ x then 0 else (x.getD i 0)⁻¹) ∧
      Canon s.2 ∧ fp s.2 = if 0 ∈ x then 0 else (∏ j ∈ Finset.range (n.val - k), x.getD j 0)⁻¹) _ _ _ _ (by simp)
    ⟨by dsimp only; omega, fun i hi => ⟨h.canon! (by omega), by rw [h.get! (by omega), if_pos (by simpa using hi)]⟩, ci, ?_⟩ ?_ ?_
  · rw [ei, ea]
    split
    · rename_i z
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem z
      rw [Finset.prod_eq_zero (Finset.mem_range.2 (hn ▸ hj)) (by rw [List.getD_eq_getElem _ _ hj, e]), inv_zero]
    · simp
  · rintro j it it' ⟨w, b⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [field.batch_inverse_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨m, hm⟩
    have mn : m.val < n.val := by omega
    obtain ⟨c1, e1⟩ := h2 m.val mn
    obtain ⟨c2, e2⟩ := q2 m.val mn
    rw [if_pos (by omega)] at e1
    step as ⟨y, hy⟩
    step as ⟨f, hf⟩
    rw [getElem!_pos _ _ (by omega), ← hy] at c1 e1
    rw [getElem!_pos _ _ (by omega), ← hf] at c2 e2
    step as ⟨f1, c3, e3⟩
    step as ⟨s, hs⟩
    step as ⟨b1, c4, e4⟩
    have split : n.val - j.val = m.val + 1 := by omega
    rw [split, Finset.prod_range_succ] at h4
    refine ⟨(s, b1), rfl, by simp [hs, h1], fun k hk => ?_, c4, ?_⟩
    · dsimp only
      rw [hs]
      by_cases km : k = m.val
      · subst km
        rw [show (w.set m f1).val[m.val]! = f1 by simp_lists, if_neg (by omega), e3, h4, e2]
        refine ⟨c3, ?_⟩
        split
        · exact zero_mul _
        · rename_i z
          have := prod_ne z (k := m.val) (by omega)
          field_simp
      · rw [show (w.set m f1).val[k]! = w.val[k]! by simp_lists]
        refine ⟨(h2 k hk).1, ?_⟩
        rw [(h2 k hk).2]
        exact if_congr (by omega) rfl rfl
    · dsimp only
      rw [e4, h4, e1, show n.val - (j.val + 1) = m.val by omega]
      split
      · exact zero_mul _
      · rename_i z
        have := prod_ne z (k := m.val + 1) (by omega)
        rw [Finset.prod_range_succ] at this
        have := right_ne_zero_of_mul this
        field_simp
  · rintro it it' ⟨w, b⟩ e ⟨h1, h2, -⟩
    simp only [field.batch_inverse_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, .of_get (by simp [h1, hn]) fun i hi => ?_⟩
    dsimp only at h1 h2 hi ⊢
    have hi' : i < x.length := by omega
    refine ⟨(h2 i (by omega)).1, ?_⟩
    rw [(h2 i (by omega)).2, if_neg (by omega), List.getD_eq_getElem _ _ hi', inverses,
      List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
end Refine.Glaze
