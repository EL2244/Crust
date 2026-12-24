import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace Graupel.Proof.Head.Theta
open Complex Real

theorem geo {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if n = 0 then 0 else r ^ n.natAbs) (2 * (r / (1 - r))) := by
  have g : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have a : HasSum (fun n : ℕ => if (n : ℤ) = 0 then 0 else r ^ (n : ℤ).natAbs) (r / (1 - r)) := by
    rw [← hasSum_nat_add_iff' 1]
    have e : ∀ n : ℕ, (if ((n + 1 : ℕ) : ℤ) = 0 then 0 else r ^ ((n + 1 : ℕ) : ℤ).natAbs) = r ^ (n + 1) := fun n => by
      rw [if_neg (by omega), Int.natAbs_natCast]
    simp only [e]
    simpa using g
  have b : HasSum (fun n : ℕ => if (-((n : ℤ) + 1)) = 0 then 0 else r ^ (-((n : ℤ) + 1)).natAbs) (r / (1 - r)) := by
    have e : ∀ n : ℕ, (if (-((n : ℤ) + 1)) = 0 then 0 else r ^ (-((n : ℤ) + 1)).natAbs) = r ^ (n + 1) := fun n => by
      rw [if_neg (by omega), show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
    simp only [e]
    exact g
  rw [two_mul]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => if n = 0 then 0 else r ^ n.natAbs) a b

theorem tail {b : ℂ} {y : ℝ} (hy : 0 < y) (hb : y ≤ b.re) :
    ∃ θ, HasSum (fun n : ℤ => cexp (-b * n ^ 2)) θ ∧ ‖θ - 1‖ ≤ 2 * (rexp (-y) / (1 - rexp (-y))) := by
  have g := geo (Real.exp_pos (-y)).le (Real.exp_lt_one_iff.2 (by linarith))
  have le : ∀ n : ℤ, ‖cexp (-b * n ^ 2) - if n = 0 then 1 else 0‖ ≤ if n = 0 then 0 else rexp (-y) ^ n.natAbs := by
    intro n
    split_ifs with h
    · simp [h]
    · have e : -b * (n : ℂ) ^ 2 = -b * ((n : ℝ) ^ 2 : ℝ) := by push_cast; rfl
      rw [sub_zero, Complex.norm_exp, e, re_mul_ofReal, ← Real.exp_nat_mul, Real.exp_le_exp, neg_re]
      have h1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.2 h
      have h2 : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [h2]
      nlinarith [mul_nonneg (sub_nonneg.2 hb) (sq_nonneg (n.natAbs : ℝ)),
        mul_nonneg hy.le (mul_nonneg (zero_le_one.trans h1) (sub_nonneg.2 h1))]
  have s := (Summable.of_norm_bounded g.summable le).hasSum
  have s1 := s.add (hasSum_ite_eq (0 : ℤ) (1 : ℂ))
  simp only [sub_add_cancel] at s1
  refine ⟨_, s1, ?_⟩
  rw [add_sub_cancel_right]
  exact s.norm_le_of_bounded g le

theorem theta {l : ℝ} (hl : 0 < l) {c : ℂ} (hc : 0 < c.re) {y : ℝ} (hy : 0 < y)
    (hb : y ≤ π ^ 2 / l * (c.re / normSq c)) :
    ∃ ρ θ : ℂ, ρ ^ 2 * c = 1 ∧ 0 < ρ.re ∧ ‖θ - 1‖ ≤ 2 * (rexp (-y) / (1 - rexp (-y))) ∧
      HasSum (fun n : ℤ => ((√(π / l))⁻¹ : ℝ) * cexp (-(l * c) * n ^ 2)) (ρ * θ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hc' : c ≠ 0 := by rintro rfl; simp at hc
  set a : ℂ := ((l / π : ℝ) : ℂ) * c with ha
  have hare : 0 < a.re := by rw [ha, re_ofReal_mul]; positivity
  have key := Complex.tsum_exp_neg_mul_int_sq hare
  obtain ⟨s, hs, -⟩ := tail (b := l * c) (y := l * c.re) (by positivity) (by rw [re_ofReal_mul])
  obtain ⟨θ, hθ, hθ1⟩ := tail (b := (π ^ 2 / l : ℝ) * c⁻¹) hy (by rwa [re_ofReal_mul, inv_re])
  have e1 : ∀ n : ℤ, -π * a * (n : ℂ) ^ 2 = -(l * c) * n ^ 2 := by
    intro n; rw [ha]; push_cast; field_simp
  have e2 : ∀ n : ℤ, -π / a * (n : ℂ) ^ 2 = -((π ^ 2 / l : ℝ) * c⁻¹) * n ^ 2 := by
    intro n; rw [ha]; push_cast; field_simp
  simp only [e1, e2, hs.tsum_eq, hθ.tsum_eq] at key
  have hroot : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by rw [one_div]; exact cpow_ofNat_inv_pow a 2
  have hre : 0 < (a ^ (1 / 2 : ℂ)).re := by
    rw [one_div, cpow_inv_two_re]; exact Real.sqrt_pos.2 (by positivity)
  have hne : a ^ (1 / 2 : ℂ) ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hq : 0 < √(π / l) := Real.sqrt_pos.2 (by positivity)
  have hq2 : (((√(π / l))⁻¹ : ℝ) : ℂ) ^ 2 = l / π := by
    rw [← ofReal_pow, inv_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp
  refine ⟨((√(π / l))⁻¹ : ℝ) * (1 / a ^ (1 / 2 : ℂ)), θ, ?_, ?_, hθ1, ?_⟩
  · rw [mul_pow, hq2, div_pow, hroot, ha]; push_cast; field_simp
  · rw [re_ofReal_mul, one_div, inv_re]
    exact mul_pos (inv_pos.2 hq) (div_pos hre (normSq_pos.2 hne))
  · rw [mul_assoc, ← key]; exact hs.mul_left _

theorem quotient_re {ρ q : ℂ} (h1 : 0 < ρ.re) (h2 : 0 < (ρ ^ 2).re) (h3 : 0 < q.re) (h4 : 0 < (q ^ 2).re) :
    0 < (ρ / q).re := by
  have hq : q ≠ 0 := by rintro rfl; simp at h3
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hq)
  simp only [sq, mul_re] at h2 h4
  have a : |ρ.im| < ρ.re := abs_lt_of_sq_lt_sq (by nlinarith) h1.le
  have b : |q.im| < q.re := abs_lt_of_sq_lt_sq (by nlinarith) h3.le
  have c : |ρ.im * q.im| < ρ.re * q.re := by
    rw [abs_mul]; exact mul_lt_mul'' a b (abs_nonneg _) (abs_nonneg _)
  linarith [neg_abs_le (ρ.im * q.im)]

theorem root_close {t T v : ℂ} {g : ℝ} (h : t ^ 2 * v = 1) (ht : 0 < t.re) (hT : ‖T - 1‖ ≤ 3 / 100)
    (hv : 123 / 128 ≤ ‖v‖) (hg : ‖T * T * v - 1‖ ≤ g) : ‖t - T‖ ≤ 11 / 10 * g := by
  have e : (t - T) * ((t + T) * v) = -(T * T * v - 1) := by linear_combination h
  have a : 97 / 100 ≤ ‖t + T‖ := by
    have := abs_re_le_norm (T - 1)
    have := re_le_norm (t + T)
    simp only [sub_re, one_re, add_re] at *
    linarith [neg_abs_le (T.re - 1)]
  have b : 97 / 100 * (123 / 128) ≤ ‖(t + T) * v‖ := by
    rw [norm_mul]; exact mul_le_mul a hv (by norm_num) (norm_nonneg _)
  have c : ‖t - T‖ * ‖(t + T) * v‖ ≤ g := by rw [← norm_mul, e, norm_neg]; exact hg
  nlinarith [norm_nonneg (t - T), mul_le_mul_of_nonneg_left b (norm_nonneg (t - T))]
end Graupel.Proof.Head.Theta
