import Mathlib
/-! # Products modulo X^d + 1, and values at the roots

Elements are functions from places to a commutative ring, read on the first d places. -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Finset
variable {R : Type} [CommRing R]

/-- Coefficient k of the product modulo X^d + 1. -/
def nega (d : ℕ) (x y : ℕ → R) (k : ℕ) : R := ∑ i ∈ range d, if i ≤ k then x i * y (k - i) else -(x i * y (d + k - i))
/-- The reversal of the low e bits. -/
def brv : ℕ → ℕ → ℕ | 0, _ => 0 | e + 1, k => 2 ^ e * (k % 2) + brv e (k / 2)
/-- The value of an element of degree d at a point. -/
def at' (d : ℕ) (x : ℕ → R) (w : R) : R := ∑ i ∈ range d, x i * w ^ i
/-- Point j of the transform of degree 2^e, for a root psi of order 2^15. -/
def pointOf (psi : R) (e j : ℕ) : R := (psi ^ 2 ^ (14 - e)) ^ (2 * brv e j + 1)

theorem brv_lt (e k : ℕ) : brv e k < 2 ^ e := by
  induction e generalizing k with
  | zero => simp [brv]
  | succ e ih =>
    have h1 := ih (k / 2)
    have h2 : k % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    rw [brv, pow_succ]
    nlinarith
theorem testBit_brv (e k j : ℕ) : (brv e k).testBit j = (decide (j < e) && k.testBit (e - 1 - j)) := by
  induction e generalizing k j with
  | zero => simp [brv]
  | succ e ih =>
    rw [brv, Nat.testBit_two_pow_mul_add _ (brv_lt e _)]
    split_ifs with hj
    · rw [ih, show e + 1 - 1 - j = (e - 1 - j) + 1 by omega, ← Nat.testBit_div_two]
      simp [hj, show j < e + 1 by omega]
    · rcases (show j = e ∨ e < j by omega) with rfl | hj'
      · simp [Nat.testBit_zero]
      · have : (k % 2).testBit (j - e) = false :=
          Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by norm_num)).trans_le (by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j - e) := Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this]; simp [show ¬ j < e + 1 by omega]
theorem brv_brv {e k : ℕ} (h : k < 2 ^ e) : brv e (brv e k) = k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_brv, testBit_brv]
  by_cases hj : j < e
  · simp [hj, show e - 1 - (e - 1 - j) = j by omega, show e - 1 - j < e by omega]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
theorem pointOf_pow {psi : R} (h : psi ^ 2 ^ 14 = -1) {e : ℕ} (he : e ≤ 14) (j : ℕ) : pointOf psi e j ^ 2 ^ e = -1 := by
  rw [pointOf, ← pow_mul, ← pow_mul, show 2 ^ (14 - e) * ((2 * brv e j + 1) * 2 ^ e) = 2 ^ 14 * (2 * brv e j + 1) by
    rw [show 2 ^ 14 = 2 ^ (14 - e) * 2 ^ e by rw [← pow_add, Nat.sub_add_cancel he]]; ring, pow_mul, h, Odd.neg_one_pow ⟨brv e j, rfl⟩]
theorem at'_nega {d : ℕ} {w : R} (h : w ^ d = -1) (x y : ℕ → R) : at' d (nega d x y) w = at' d x w * at' d y w := by
  simp only [at', nega]
  rw [sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hi).le
  rw [sum_range_add, show range (i + m) = range (m + i) by rw [add_comm], sum_range_add, add_comm]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [if_pos (by omega), Nat.add_sub_cancel_left, pow_add]; ring
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [if_neg (by omega), show i + m + j - i = m + j by omega]
    have e : w ^ i * w ^ (m + j) = -w ^ j := by rw [← pow_add, ← add_assoc, pow_add, h]; ring
    linear_combination (-(x i * y (m + j))) * e
theorem nega_map {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (x y : ℕ → R) (k : ℕ) :
    f (nega d x y k) = nega d (f ∘ x) (f ∘ y) k := by
  simp only [nega, map_sum, apply_ite f, map_mul, map_neg, Function.comp]
theorem nega_congr {d : ℕ} {x x' y y' : ℕ → R} (hx : ∀ i < d, x i = x' i) (hy : ∀ i < d, y i = y' i) {k : ℕ} (hk : k < d) :
    nega d x y k = nega d x' y' k := by
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  split_ifs with h
  · rw [hx i hi, hy (k - i) (by omega)]
  · rw [hx i hi, hy (d + k - i) (by omega)]
theorem nega_modEq {d : ℕ} {m : ℤ} {x x' y y' : ℕ → ℤ} (hx : ∀ i < d, x i ≡ x' i [ZMOD m]) (hy : ∀ i < d, y i ≡ y' i [ZMOD m])
    {k : ℕ} (hk : k < d) : nega d x y k ≡ nega d x' y' k [ZMOD m] := by
  refine Int.ModEq.sum fun i hi => ?_
  rw [mem_range] at hi
  split_ifs with h
  · exact (hx i hi).mul (hy _ (by omega))
  · exact ((hx i hi).mul (hy _ (by omega))).neg
theorem nega_abs_le {d : ℕ} {x y : ℕ → ℤ} {a b : ℤ} (hx : ∀ i < d, |x i| ≤ a) (hy : ∀ i < d, |y i| ≤ b) {k : ℕ} (hk : k < d) :
    |nega d x y k| ≤ d * (a * b) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hx 0 (by omega))
  have hb : 0 ≤ b := (abs_nonneg _).trans (hy 0 (by omega))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (d : ℤ) * (a * b) = ∑ _i ∈ range d, a * b by simp]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  split_ifs with h
  · rw [abs_mul]; exact mul_le_mul (hx i hi) (hy _ (by omega)) (abs_nonneg _) ha
  · rw [abs_neg, abs_mul]; exact mul_le_mul (hx i hi) (hy _ (by omega)) (abs_nonneg _) ha
end Refine.MoulinUnaided.Ring
