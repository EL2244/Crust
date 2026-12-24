import Aggregate.Circuit.Statement.Constants
/-! # Compact Decompose and UseHint: arithmetic and ranges

This module shows that FIPS 204's HighBits, the test LowBits > 0 and UseHint can be read off k' in the split 32 r - 1
mod q = k' + 32 v with 0 <= k' < 32, which a slot's plane block holds with v = v' + x (section 2 of specs/aggregate-inner-proof.md). It also proves that bits
with weights 1, 2, ..., 2^(t-1) and a top weight w with 0 <= w <= 2^t reach
exactly the integers from 0 to 2^t - 1 + w. So the 18 bits of v' with top weight 130,816 give exactly 0 to gamma2 - 1. -/

namespace Aggregate.Circuit.Compact

open Aggregate.Circuit

/-- `bit b` is the Boolean `b` read as an integer: 1 for `true` and 0 for `false`. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl
theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp

/-- The residue y = (32 r - 1) mod q, which lies in [0, q). The inner proof writes this value for each coefficient w of A
z - c t1 2^13 as k' + 32 (v' + x). -/
def yOf (r : ℤ) : ℤ := (32 * r - 1) % q
/-- The low part k' = y mod 32 of `yOf r`, so that 0 <= k' < 32 and y = k' + 32 v for an integer v. -/
def kOf (r : ℤ) : ℤ := yOf r % 32
/-- The quotient j in 31 - k' = 2 j + b, where b is a bit. HighBits and UseHint of r are read off j and b. -/
def jOf (k' : ℤ) : ℤ := (31 - k') / 2
/-- The bit b in 31 - k' = 2 j + b, true exactly when 31 - k' is odd. LowBits of r is positive exactly when b is false. -/
def bOf (k' : ℤ) : Bool := decide ((31 - k') % 2 = 1)

theorem decompose_emod (r : ℤ) : decompose (r % q) = decompose r := by
  simp [decompose, Int.emod_emod_of_dvd]

theorem yOf_emod (r : ℤ) : yOf (r % q) = yOf r := by
  unfold yOf q; omega

theorem decompose_param (k v : ℤ) (hk0 : 0 ≤ k) (hk : k < 32) (hv0 : 0 ≤ v) (hv : v < 261888) :
    (decompose (1 + 261888 * k + v)).1 = (k / 2 + k % 2) % 16 ∧
    ((decompose (1 + 261888 * k + v)).2 > 0 ↔ k % 2 = 0) := by
  have hm : (1 + 261888 * k + v) % 8380417 = 1 + 261888 * k + v := by omega
  rewrite [decompose]
  unfold modpm
  simp only [q, γ2, hm]
  interval_cases k <;> split_ifs <;> (constructor <;> simp only [] <;> omega)

theorem yOf_param (k v : ℤ) (hk0 : 0 ≤ k) (hk : k < 32) (hv0 : 0 ≤ v) (hv : v < 261888) :
    yOf (1 + 261888 * k + v) = 31 - k + 32 * v := by
  unfold yOf q
  have : 32 * (1 + 261888 * k + v) - 1 = (31 - k + 32 * v) + 8380417 * k := by ring
  rw [this, Int.add_mul_emod_self_left]
  omega

theorem decompose_compact (r : ℤ) :
    highBits r = (jOf (kOf r) + bit (bOf (kOf r))) % 16 ∧
    (lowBits r > 0 ↔ bOf (kOf r) = false) := by
  have hq : (0 : ℤ) < q := by decide
  have h0 := Int.emod_nonneg r hq.ne'
  have h1 := Int.emod_lt_of_pos r hq
  rewrite [highBits, lowBits]
  unfold kOf
  rw [← decompose_emod, ← yOf_emod]
  generalize r % q = ρ at *
  by_cases hz : ρ = 0
  · subst hz; decide +kernel
  · have hq' : q = 8380417 := rfl
    obtain ⟨k, v, hk0, hk, hv0, hv, rfl⟩ :
        ∃ k v : ℤ, 0 ≤ k ∧ k < 32 ∧ 0 ≤ v ∧ v < 261888 ∧ ρ = 1 + 261888 * k + v :=
      ⟨(ρ - 1) / 261888, (ρ - 1) % 261888, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨ha, hb⟩ := decompose_param k v hk0 hk hv0 hv
    rw [ha, hb, yOf_param k v hk0 hk hv0 hv]
    have hk' : (31 - k + 32 * v) % 32 = 31 - k := by omega
    rw [hk']
    unfold jOf bOf bit
    have e : 31 - (31 - k) = k := by ring
    rw [e]
    by_cases hodd : k % 2 = 1
    · simp [hodd]
    · have : k % 2 = 0 := by omega
      simp [this]

theorem useHint_compact (h : Bool) (r : ℤ) :
    useHint h r = (jOf (kOf r) + bit (xor (bOf (kOf r)) h)) % 16 := by
  obtain ⟨h1, h2⟩ := decompose_compact r
  rewrite [highBits] at h1
  rewrite [lowBits] at h2
  rewrite [useHint]
  simp only [m_eq, h1]
  generalize bOf (kOf r) = b at *
  generalize jOf (kOf r) = j at *
  cases b <;> cases h <;> simp at h2 ⊢
  · simp [h2]
  · have : ¬ (0 < (decompose r).2) := by omega
    simp [this, h2]

theorem yOf_iff (r y : ℤ) (h0 : 0 ≤ y) (h1 : y < q) : (32 * r ≡ y + 1 [ZMOD q]) ↔ y = yOf r := by
  unfold yOf Int.ModEq q at *
  omega

/-- The little-endian value of `t` bits: the sum of 2^i over the indices i of the set bits. -/
def bitsVal {t : ℕ} (b : Fin t → Bool) : ℤ := ∑ i : Fin t, 2 ^ (i : ℕ) * bit (b i)

theorem bitsVal_range {t : ℕ} (b : Fin t → Bool) : 0 ≤ bitsVal b ∧ bitsVal b ≤ 2 ^ t - 1 := by
  induction t with
  | zero => simp [bitsVal]
  | succ t ih =>
    have := ih (fun i => b i.castSucc)
    unfold bitsVal at *
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hb0 := bit_nonneg (b (Fin.last t))
    have hb1 := bit_le_one (b (Fin.last t))
    have hp : (0 : ℤ) < 2 ^ t := by positivity
    constructor <;> [nlinarith; (rw [pow_succ]; nlinarith)]

theorem bitsVal_surj (t : ℕ) (n : ℤ) (h0 : 0 ≤ n) (h1 : n ≤ 2 ^ t - 1) :
    ∃ b : Fin t → Bool, bitsVal b = n := by
  induction t generalizing n with
  | zero => exact ⟨Fin.elim0, by simp [bitsVal] at *; omega⟩
  | succ t ih =>
    rw [pow_succ] at h1
    by_cases hn : n ≤ 2 ^ t - 1
    · obtain ⟨b, hb⟩ := ih n h0 hn
      refine ⟨Fin.snoc b false, ?_⟩
      unfold bitsVal at *
      rw [Fin.sum_univ_castSucc]
      simp [hb]
    · obtain ⟨b, hb⟩ := ih (n - 2 ^ t) (by omega) (by omega)
      refine ⟨Fin.snoc b true, ?_⟩
      unfold bitsVal at *
      rw [Fin.sum_univ_castSucc]
      simp [hb]

/-- The t + 1 bits of a subset sum. The field `low` holds `t` bits of weights 1, 2, ..., 2^(t-1), and the field `top`
holds one bit whose weight is given apart. -/
structure Ranged (t : ℕ) where
  low : Fin t → Bool
  top : Bool

/-- The subset sum that the bits of `a` select under top weight `w`. It is the value of the `low` bits, plus `w` if `top`
is set. -/
def Ranged.val {t : ℕ} (w : ℤ) (a : Ranged t) : ℤ := bitsVal a.low + w * bit a.top

theorem ranged_iff (t : ℕ) (w n : ℤ) (hw0 : 0 ≤ w) (hw : w ≤ 2 ^ t) :
    (∃ a : Ranged t, a.val w = n) ↔ 0 ≤ n ∧ n ≤ 2 ^ t - 1 + w := by
  constructor
  · rintro ⟨⟨l, tp⟩, rfl⟩
    have := bitsVal_range l
    unfold Ranged.val
    cases tp <;> simp <;> omega
  · rintro ⟨h0, h1⟩
    by_cases hn : n ≤ 2 ^ t - 1
    · obtain ⟨b, hb⟩ := bitsVal_surj t n h0 hn
      exact ⟨⟨b, false⟩, by simp [Ranged.val, hb]⟩
    · obtain ⟨b, hb⟩ := bitsVal_surj t (n - w) (by omega) (by omega)
      exact ⟨⟨b, true⟩, by simp [Ranged.val, hb]⟩

/-- The value v' of 18 bits with weights 1, 2, ..., 2^16 and 130816, as in the plane block of section 2 of specs/aggregate-inner-proof.md.
These bits reach exactly the integers from 0 to `γ2` - 1. -/
def vVal (a : Ranged 17) : ℤ := a.val 130816

theorem v_range (v : ℤ) : (∃ a, vVal a = v) ↔ 0 ≤ v ∧ v < γ2 := by
  have := ranged_iff 17 130816 v (by norm_num) (by norm_num)
  unfold vVal γ2
  rw [this]; omega

end Aggregate.Circuit.Compact
