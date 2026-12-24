import Ml87.Pingo.Proof.LiftSize.Program
/-! # Means of powers of cosines over five angles -/
noncomputable section
namespace Ml87.Pingo.Lift.Size
open Finset Real

theorem cos_pow (θ : ℝ) (k : ℕ) : cos θ ^ k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) / 2 ^ k * cos (((2 * j - k : ℤ) : ℝ) * θ) := by
  have h : ((2 * cos θ : ℝ) : ℂ) ^ k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Complex.exp ((((2 * j - k : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos, add_pow]
    refine sum_congr rfl fun j hj => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.1 hj))]
    congr 2; push_cast; ring
  have := congrArg Complex.re h
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at this
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
  rw [eq_div_of_mul_eq (pow_ne_zero k two_ne_zero) ((mul_comm ..).trans ((mul_pow ..).symm.trans this)), sum_div]
  exact sum_congr rfl fun j _ => by ring
/-- The five angles. -/
def angle (φ : ℝ) (r : Fin 5) : ℝ := φ - 2 * π * r.val / 5
theorem cos_sum (φ : ℝ) (m : ℤ) : ∑ r, cos (m * angle φ r) = if 5 ∣ m then 5 * cos (m * φ) else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    have e (r : Fin 5) : cos ((5 * n : ℤ) * angle φ r) = cos ((5 * n : ℤ) * φ) := by
      rw [← cos_sub_int_mul_two_pi (_ * φ) (n * r.val)]; congr 1; unfold angle; push_cast; ring
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have s : sin (m * π / 5) ≠ 0 := fun z => by
    obtain ⟨n, e⟩ := sin_eq_zero_iff.1 z
    refine h ⟨n, ?_⟩
    have : (m : ℝ) = 5 * n := mul_right_cancel₀ pi_ne_zero (by linarith)
    exact_mod_cast this
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero s) ?_
  have t := sum_range_sub' (fun r : ℕ => sin (m * φ + m * π / 5 - r * (2 * π * m / 5))) 5
  rw [show m * φ + m * π / 5 - (5 : ℕ) * (2 * π * m / 5) = m * φ + m * π / 5 - (0 : ℕ) * (2 * π * m / 5) - m * (2 * π) by push_cast; ring,
    sin_sub_int_mul_two_pi, sub_self] at t
  unfold angle
  rw [mul_zero, mul_sum, Fin.sum_univ_eq_sum_range (fun r => 2 * sin (m * π / 5) * cos (m * (φ - 2 * π * r / 5))), ← t]
  refine sum_congr rfl fun r _ => ?_
  rw [sin_sub_sin]; congr 2 <;> push_cast <;> ring_nf
theorem pow_sum (φ : ℝ) (k : ℕ) : ∑ r, cos (angle φ r) ^ k = 5 * (mid k + ∑ j ∈ range (k + 1),
    ((if 2 * j ≠ k ∧ (k + 3 * j) % 5 = 0 then k.choose j else 0 : ℕ) : ℝ) / 2 ^ k * cos (((2 * j - k : ℤ) : ℝ) * φ)) := by
  have m : (mid k : ℝ) = ∑ j ∈ range (k + 1), if 2 * j = k then (k.choose j : ℝ) / 2 ^ k else 0 := by
    unfold mid
    split_ifs with h
    · rw [sum_eq_single (k / 2) (fun j _ n => if_neg (by omega)) fun n => absurd (mem_range.2 (by omega)) n, if_pos (by omega)]; push_cast; rfl
    · rw [sum_eq_zero fun j _ => if_neg (by omega), Rat.cast_zero]
  simp only [cos_pow (angle φ _)]
  rw [sum_comm, m, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, cos_sum]
  by_cases a : 2 * j = k
  · have z : (2 * j - k : ℤ) = 0 := by omega
    rw [z, if_pos (dvd_zero _), if_pos a, if_neg (by omega)]; simp; ring
  · by_cases b : (k + 3 * j) % 5 = 0
    · rw [if_pos (by omega), if_neg a, if_pos ⟨a, b⟩]; ring
    · rw [if_neg (by omega), if_neg a, if_neg fun c => b c.2]; simp
theorem side_eq (k : ℕ) : (side k : ℝ) = ∑ j ∈ range (k + 1), ((if 2 * j ≠ k ∧ (k + 3 * j) % 5 = 0 then k.choose j else 0 : ℕ) : ℝ) / 2 ^ k := by
  rw [side, ← sum_div, ← Nat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]; rfl
theorem pow_near (φ : ℝ) (k : ℕ) : |∑ r, cos (angle φ r) ^ k - 5 * mid k| ≤ 5 * side k := by
  rw [pow_sum, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), side_eq]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)) (by norm_num)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
theorem pow_zero' (k : ℕ) : ∑ r, cos (angle 0 r) ^ k = 5 * (mid k + side k) := by
  simp only [pow_sum, side_eq, mul_zero, cos_zero, mul_one]

/-- The value of a list of coefficients. -/
def ev (u : ℝ) : List ℚ → ℝ | [] => 0 | a :: p => a + u * ev u p
theorem ev_add (u : ℝ) : ∀ p q, ev u (add p q) = ev u p + ev u q
  | [], q => by simp [add, ev]
  | a :: p, [] => by simp [add, ev]
  | a :: p, b :: q => by simp only [add, ev, ev_add u p q]; push_cast; ring
theorem ev_map (u : ℝ) (c : ℚ) : ∀ p, ev u (p.map (c * ·)) = c * ev u p
  | [] => by simp [ev]
  | a :: p => by simp only [List.map, ev, ev_map u c p]; push_cast; ring
theorem ev_series (u : ℝ) (α e A C : ℚ) : ∀ n j, ev u (series α e A C j n) = ∑ i ∈ range n, (bin α (j + i) : ℝ) * (e + A * u + C * u ^ 2) ^ i
  | 0, _ => by simp [series, ev]
  | n + 1, j => by
    rw [sum_range_succ']
    simp only [series, times, ev_add, ev_map, ev, ev_series u α e A C n, pow_succ, ← mul_assoc, ← sum_mul, add_assoc j, add_comm 1]
    push_cast; ring_nf
theorem sum_le_weigh (φ : ℝ) : ∀ p k, ∑ r, cos (angle φ r) ^ k * ev (cos (angle φ r)) p ≤ 5 * weigh (fun j c => c * mid j + |c| * side j) k p
  | [], _ => by simp [ev, weigh]
  | a :: p, k => by
    have h := sum_le_weigh φ p (k + 1)
    have n := pow_near φ k
    have b : a * (∑ r, cos (angle φ r) ^ k - 5 * mid k) ≤ |(a : ℝ)| * (5 * side k) :=
      (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left n (abs_nonneg _)))
    simp only [ev, weigh, mul_add, sum_add_distrib, ← mul_assoc, ← pow_succ, ← sum_mul]
    push_cast; linarith
theorem sum_eq_weigh : ∀ p k, ∑ r, cos (angle 0 r) ^ k * ev (cos (angle 0 r)) p = 5 * weigh (fun j c => c * (mid j + side j)) k p
  | [], _ => by simp [ev, weigh]
  | a :: p, k => by
    simp only [ev, weigh, mul_add (_ ^ k), sum_add_distrib, ← mul_assoc, ← pow_succ, ← sum_mul, sum_eq_weigh p, pow_zero']
    push_cast; ring
end Ml87.Pingo.Lift.Size
