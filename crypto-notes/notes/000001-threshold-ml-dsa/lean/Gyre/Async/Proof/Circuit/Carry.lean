import Gyre.Async.Proof.Circuit.CarrySign
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async.Circuit
open Classical Finset

namespace Carry

theorem cmp_split {P A B a b : ℕ} (ha : a < P) (hb : b < P) :
    a + P * A ≤ b + P * B ↔ A < B ∨ A = B ∧ a ≤ b := by
  constructor
  · intro h
    rcases lt_trichotomy A B with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1
      exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul (le_refl P) h1
      rw [Nat.mul_succ] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have := Nat.mul_le_mul (le_refl P) h
      rw [Nat.mul_succ] at this
      omega
    · omega

theorem cmp_step (t T n : ℕ) :
    Carry.ind (t % 2 ^ (n + 2) ≤ T % 2 ^ (n + 2)) =
      Carry.ind (t / 2 ^ n % 4 < T / 2 ^ n % 4) +
        Carry.ind (t / 2 ^ n % 4 = T / 2 ^ n % 4) * Carry.ind (t % 2 ^ n ≤ T % 2 ^ n) := by
  have hP : 0 < 2 ^ n := by positivity
  have key := cmp_split (A := t / 2 ^ n % 4) (B := T / 2 ^ n % 4) (Nat.mod_lt t hP) (Nat.mod_lt T hP)
  rw [pow_add, Nat.mod_mul, Nat.mod_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  simp only [Carry.ind, key]
  split_ifs <;> omega

theorem bit_high (R j : ℕ) :
    2 * (R / 2 ^ (2 * j + 10) % 2) + R / 2 ^ (2 * j + 9) % 2 = R / 2 ^ 8 / 2 ^ (2 * j + 1) % 4 := by
  rw [show 2 * j + 10 = 8 + (2 * j + 1) + 1 by omega, show 2 * j + 9 = 8 + (2 * j + 1) by omega, pow_succ, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem chained_eq (d R : Vec 6 Fq) (c : Fin (6 * 256)) (j : ℕ) :
    chained d (fun i c => (((R c).val / 2 ^ i % 2 : ℕ) : Fq)) j c =
      (Carry.ind (th (d c) % 2 ^ (2 * j + 1) ≤ (R c).val / 2 ^ 8 % 2 ^ (2 * j + 1)) : ℕ) := by
  have m (a : ℕ) : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  induction j with
  | zero =>
    have h : Carry.ind (th (d c) % 2 ^ (2 * 0 + 1) ≤ (R c).val / 2 ^ 8 % 2 ^ (2 * 0 + 1)) =
        if th (d c) % 2 = 0 then 1 else (R c).val / 2 ^ 8 % 2 := by
      simp only [Carry.ind]
      split_ifs <;> omega
    rw [h]
    simp only [chained]
    split_ifs <;> simp
  | succ j ih =>
    simp only [chained, Pi.add_apply, Pi.mul_apply]
    rw [ih, Carry.two_bits _ _ _ c (m _) (m _) rfl rfl, Carry.two_bits _ _ _ c (m _) (m _) rfl rfl,
      bit_high, ← Nat.cast_mul, ← Nat.cast_add, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, cmp_step]

def wraps (d R : Fq) : ℕ := Carry.ind (2 ^ 8 * th d ≤ R.val)

theorem wraps_cases (d R : Fq) :
    wraps d R = 1 ∧ 2 ^ 8 * th d ≤ R.val ∨ wraps d R = 0 ∧ R.val < 2 ^ 8 * th d := by
  rw [wraps, Carry.ind_eq]
  split_ifs <;> omega

theorem th_le (d : Fq) : 2 ^ 8 * th d + d.val ≤ 8380417 := by
  have : d.val < 8380417 := ZMod.val_lt d
  have : th d = (8380417 - d.val) / 2 ^ 8 := rfl
  omega

theorem chained_seven (d R : Vec 6 Fq) (c : Fin (6 * 256)) :
    chained d (fun i c => (((R c).val / 2 ^ i % 2 : ℕ) : Fq)) 7 c = (wraps (d c) (R c) : ℕ) := by
  rw [chained_eq, wraps]
  have ht := th_le (d c)
  have hR : (R c).val < 8380417 := ZMod.val_lt (R c)
  rw [Nat.mod_eq_of_lt (show th (d c) < 2 ^ (2 * 7 + 1) by norm_num; omega),
    Nat.mod_eq_of_lt (show (R c).val / 2 ^ 8 < 2 ^ (2 * 7 + 1) by norm_num; omega),
    show th (d c) ≤ (R c).val / 2 ^ 8 ↔ 2 ^ 8 * th (d c) ≤ (R c).val by omega]

theorem lift_add (d R : Fq) : lift d (d + R) = d.val + R.val - q * wraps d R := by
  have hR : R.val < 8380417 := ZMod.val_lt R
  have ht := th_le d
  have hw := wraps_cases d R
  have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  obtain ⟨a, ha, hl⟩ : ∃ a < q, a + 2 ^ 8 * th d + q * wraps d R = R.val + q :=
    ⟨R.val + q - 2 ^ 8 * th d - q * wraps d R, by simp only [q]; omega, by simp only [q]; omega⟩
  have h : d + R - (off d : ℤ) = (a : Fq) := by
    have := congrArg (Nat.cast : ℕ → Fq) hl
    simp only [Nat.cast_add, Nat.cast_mul, hq, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat] at this
    simp only [off, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq, ZMod.natCast_zmod_val,
      Int.cast_pow, Int.cast_ofNat]
    linear_combination -this
  rw [lift, h, ZMod.val_cast_of_lt ha, off]
  zify at hl
  linear_combination hl

theorem digit_eq (d R : Fq) (u : ZMod 16) {e z : ℕ} (he : e < 16)
    (h : e + R.val % 16 + 1 = u.val + wraps d R + 16 * z) :
    (u - (lift d (d + R) : ℤ) + (d.val : ℕ) - 1 : ZMod 16).val = e := by
  have hq : ((q : ℕ) : ZMod 16) = 1 := by decide
  have h16 : (16 : ZMod 16) = 0 := by decide
  have h' := congrArg (Nat.cast : ℕ → ZMod 16) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_zmod_val, h16,
    zero_mul, add_zero] at h'
  have : (u - (lift d (d + R) : ℤ) + (d.val : ℕ) - 1 : ZMod 16) = e := by
    rw [lift_add]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq]
    linear_combination -h'
  rw [this, ZMod.val_cast_of_lt he]

end Carry

theorem carry : Carry := by
  intro d R u
  rw [CarrySign.rounded_eq]
  funext c
  have hw := Carry.chained_seven d R c
  have hs := CarrySign.s3_bits (fun c => (u c).val) (fun c => (R c).val) c
  have ho : Carry.wraps (d c) (R c) < 2 := by have := Carry.wraps_cases (d c) (R c); omega
  have h3 := CarrySign.sgn_last (R c).val (ZMod.val_lt (u c)) ho
  obtain ⟨e, he, h⟩ := Carry.borrows (R c).val (ZMod.val_lt (u c)) ho
  have hd : digits d (w1Of d (d + R) u) c = e := congrArg Nat.cast (Carry.digit_eq (d c) (R c) (u c) he h)
  have h' := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, hs, hw, hd]
  rw [nsmul_eq_mul, nsmul_eq_mul]
  linear_combination h3 - h'

end Gyre.Async.Circuit
