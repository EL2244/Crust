import Refine.MoulinMajority.Proof.Engine.Odd
open Moulin MoulinMajority
noncomputable section
namespace Refine.Moulin.Check
open Finset Moulin.Proof
open MoulinMajority.Check (weightAt)
variable {w : Fp} {K m t h : ℕ}

def spread (w : Fp) (K m t h : ℕ) (a : ℕ → Fp) (p : ℕ) : Fp := ∑ u ∈ range (2 ^ h),
  w ^ (2 * m * p * u) * (w ^ (t + m * u) * (K : Fp)⁻¹ * ∑ q ∈ range (2 ^ h), w⁻¹ ^ (2 * (t + m * u) * q) * a q)
theorem spread_zero (a : ℕ → Fp) (p : ℕ) : spread w K m t 0 a p = a 0 * (w ^ t * (K : Fp)⁻¹) := by
  simp [spread, mul_comm]
theorem spread_congr {a b : ℕ → Fp} (e : ∀ q < 2 ^ h, a q = b q) (p : ℕ) : spread w K m t h a p = spread w K m t h b p :=
  sum_congr rfl fun _ _ => by rw [sum_congr rfl fun q hq => by rw [e q (mem_range.1 hq)]]
theorem spread_succ (hw : w ^ K = -1) (hK : m * 2 ^ (h + 1) = K) (a : ℕ → Fp) (p : ℕ) :
    spread w K m t (h + 1) a p = spread w K (2 * m) t h (fun q => a q + a (2 ^ h + q) * w⁻¹ ^ (t * 2 ^ (h + 1))) p +
      spread w K (2 * m) (t + m) h (fun q => a q - a (2 ^ h + q) * w⁻¹ ^ (t * 2 ^ (h + 1))) p * w ^ (p * (2 * m)) := by
  have hi : w⁻¹ ^ K = -1 := by rw [inv_pow, hw, inv_neg, inv_one]
  have half (s : ℕ) : ∑ q ∈ range (2 ^ (h + 1)), w⁻¹ ^ (2 * (t + m * s) * q) * a q = ∑ q ∈ range (2 ^ h),
      w⁻¹ ^ (2 * (t + m * s) * q) * (a q + (-1) ^ s * (a (2 ^ h + q) * w⁻¹ ^ (t * 2 ^ (h + 1)))) := by
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← hi, ← pow_mul, ← hK, ← mul_two, show 2 * (t + m * s) * (2 ^ h + q) =
      2 * (t + m * s) * q + (m * 2 ^ (h + 1) * s + t * (2 ^ h * 2)) by ring, pow_add, pow_add]
    ring
  unfold spread
  rw [sum_mul]
  simp only [half]
  rw [pow_succ' 2 h, sum_even_odd]
  congr 1 <;> refine sum_congr rfl fun u _ => ?_
  · rw [pow_mul (-1 : Fp), neg_one_sq, one_pow, show t + m * (2 * u) = t + 2 * m * u by ring,
      show 2 * m * p * (2 * u) = 2 * (2 * m) * p * u by ring]
    simp only [one_mul]
  · rw [pow_succ (-1 : Fp), pow_mul (-1 : Fp), neg_one_sq, one_pow, show t + m * (2 * u + 1) = t + m + 2 * m * u by ring,
      show 2 * m * p * (2 * u + 1) = 2 * (2 * m) * p * u + p * (2 * m) by ring, pow_add]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    ring
theorem spread_shift (hw : w ^ K = -1) (hK : m * 2 ^ h = K) (a : ℕ → Fp) (p : ℕ) :
    spread w K m t h a (2 ^ h + p) = spread w K m t h a p := sum_congr rfl fun u _ => by
  rw [show 2 * m * (2 ^ h + p) * u = m * 2 ^ h * (2 * u) + 2 * m * p * u by ring, pow_add, hK, pow_mul w K, hw, pow_mul (-1 : Fp)]
  simp
theorem spread_high (hw : w ^ K = -1) (hK : m * 2 ^ (h + 1) = K) (a : ℕ → Fp) (p : ℕ) :
    spread w K m t (h + 1) a (2 ^ h + p) = spread w K (2 * m) t h (fun q => a q + a (2 ^ h + q) * w⁻¹ ^ (t * 2 ^ (h + 1))) p -
      spread w K (2 * m) (t + m) h (fun q => a q - a (2 ^ h + q) * w⁻¹ ^ (t * 2 ^ (h + 1))) p * w ^ (p * (2 * m)) := by
  have e : 2 * m * 2 ^ h = K := by rw [← hK]; ring
  rw [spread_succ hw hK, spread_shift hw e, spread_shift hw e, show (2 ^ h + p) * (2 * m) = K + p * (2 * m) by rw [← e]; ring,
    pow_add w, hw]
  ring
theorem spread_top (hc : ((2 ^ h : ℕ) : Fp) ≠ 0) (hw : IsPrimitiveRoot w (2 * 2 ^ h)) (a : ℕ → Fp) (p : ℕ) (x : ℕ → Fp)
    (hx : ∀ i < 2 ^ h, x i = w ^ (2 * i)) :
    spread w (2 ^ h) 1 0 h a p = ∑ l ∈ range (2 ^ h), weightAt (range (2 ^ h)) x l (w ^ (2 * p + 1)) * a l := by
  have hk := Nat.two_pow_pos h
  have e : w ^ (2 * 2 ^ h - 2) = w⁻¹ ^ 2 := by
    rw [inv_pow]; refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show 2 * 2 ^ h - 2 + 2 = 2 * 2 ^ h by omega, hw.pow_eq_one]
  rw [← odd_value hk hc hw a p x hx, e]
  refine sum_congr rfl fun u _ => ?_
  simp only [← sq, ← pow_mul, zero_add, one_mul, mul_one, mul_assoc]
  ring

def turn (K : ℕ) (k : ℕ) : ℕ := if k < 2 then 0 else turn K (k / 2) / 2 + k % 2 * (K / 2)
theorem turn_even {k : ℕ} (hk : 0 < k) : turn K (2 * k) = turn K k / 2 := by
  rw [turn, if_neg (by omega), show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega]; simp
theorem turn_odd {k : ℕ} (hk : 0 < k) : turn K (2 * k + 1) = turn K k / 2 + K / 2 := by
  rw [turn, if_neg (by omega), show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]; simp
theorem turn_lt (hK : 0 < K) (k : ℕ) : turn K k < K := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [turn]
    split_ifs with h
    · exact hK
    · have := ih (k / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one k with e | e <;> rw [e] <;> omega
theorem root_down (hw : w ^ (2 * K) = 1) {e : ℕ} (he : e < K) : w ^ ((2 * K - e) % (2 * K)) = w⁻¹ ^ e := by
  rw [← pow_eq_pow_mod _ hw, inv_pow]; refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, show 2 * K - e + e = 2 * K by omega, hw]
end Refine.Moulin.Check
