import Graupel.Proof.Rejection.LpSpec
import Graupel.Proof.Rejection.NumKapInt
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset Polynomial
open scoped Nat NNReal ENNReal

namespace Mldsa.LawG.Num.Kap

lemma h_two (y : ℝ) : h' 2 y = (y ^ 2 - 1) / √2 := by
  have : He' 2 y = y ^ 2 - 1 := by
    simp [He', hermite_succ]; ring
  simp [h', this]

lemma X_eq (A y : ℝ) : A + h' 2 y = (√2 * A + (y ^ 2 - 1)) / √2 := by
  rw [h_two]; field_simp

lemma nrm_nonneg (p : ℝ) (g : ℝ → ℝ) : 0 ≤ nrm gaussian₁ p g :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma nrm_pow {q : ℕ} (hq : 1 ≤ q) (g : ℝ → ℝ) :
    nrm gaussian₁ (2 * q) g ^ (2 * q) = ∫ y, |g y| ^ (2 * (q : ℝ)) ∂gaussian₁ := by
  have h0 : 0 ≤ ∫ y, |g y| ^ (2 * (q : ℝ)) ∂gaussian₁ :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hq' : (2 * (q : ℝ)) ≠ 0 := by positivity
  unfold nrm
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  push_cast
  rw [one_div_mul_cancel hq', Real.rpow_one]

lemma psi_pow {q : ℕ} (hq : 1 ≤ q) (A : ℝ) :
    (2 * nrm gaussian₁ (2 * q) (fun y => A + h' 2 y) ^ 2) ^ q = II (2 * q) 0 (√2 * A) := by
  rw [mul_pow, ← pow_mul, nrm_pow hq, II, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) := by push_cast; ring
  simp only [mul_zero, He0, one_mul]
  rw [e, Real.rpow_natCast, Even.pow_abs (even_two_mul q), X_eq, div_pow, pow_mul (√2),
    Real.sq_sqrt (by norm_num)]
  field_simp

lemma jA_sq {q : ℕ} (hq : 1 ≤ q) (A : ℝ) (m : ℕ) :
    jA q A m ^ 2 = II (2 * q - 1) m (√2 * A) ^ 2 /
      (2 * ((2 * m)! : ℝ) * (2 * nrm gaussian₁ (2 * q) (fun y => A + h' 2 y) ^ 2) ^ (2 * q - 2)) := by
  have e : ∫ y, (A + h' 2 y) ^ (2 * q - 1) * h' (2 * m) y ∂gaussian₁ =
      II (2 * q - 1) m (√2 * A) / (√2 ^ (2 * q - 1) * √((2 * m)! : ℝ)) := by
    rw [II, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only []
    rw [X_eq, div_pow, h']
    field_simp
  unfold jA pairJ
  rw [e, div_pow, div_pow, mul_pow, ← pow_mul, mul_comm (2 * q - 1) 2, pow_mul,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), div_div, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm (2 * q - 2) 2]
  congr 1
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [show 2 * (r + 1) - 1 = (2 * (r + 1) - 2) + 1 by omega, pow_succ]
  ring

lemma jA_le {q : ℕ} (hq : 1 ≤ q) (A : ℝ) (m : ℕ) :
    jA q A m ^ 2 ≤ nrm gaussian₁ (2 * q) (fun y => A + h' 2 y) ^ 2 * nrm gaussian₁ (2 * q) (h' (2 * m)) ^ 2 := by
  set n := nrm gaussian₁ (2 * q) (fun y => A + h' 2 y) with hn
  set v := nrm gaussian₁ (2 * q) (h' (2 * m)) with hv
  have hn0 : 0 ≤ n := nrm_nonneg _ _
  have hv0 : 0 ≤ v := nrm_nonneg _ _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : ((2 * q - 1 : ℕ) : ℝ) = 2 * q - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpos : (0 : ℝ) < 2 * q - 1 := by linarith
  have hpq : (2 * (q : ℝ) / (2 * q - 1)).HolderConjugate (2 * q) := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hpos]; linarith
    · field_simp; ring
  have hm1 : MemLp (fun y => |(A + h' 2 y) ^ (2 * q - 1)|)
      (ENNReal.ofReal (2 * (q : ℝ) / (2 * q - 1))) gaussian₁ := by
    have := (herm_polymem ((C A + C (√2)⁻¹ * (X ^ 2 - 1)) ^ (2 * q - 1))
      (2 * (q : ℝ) / (2 * q - 1)).toNNReal).abs
    convert this using 2 with y
    · simp only [Pi.abs_apply, eval_pow, eval_X, eval_sub, eval_one, eval_add, eval_C, eval_mul, h_two]
      rw [div_eq_inv_mul]
    · rfl
  have hm2 : MemLp (fun y => |h' (2 * m) y|) (ENNReal.ofReal (2 * (q : ℝ))) gaussian₁ :=
    (herm_hmem (2 * m) (2 * (q : ℝ)).toNNReal).2.abs
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ => abs_nonneg _) hm1 hm2
  have e1 : (∫ y, |(A + h' 2 y) ^ (2 * q - 1)| ^ (2 * (q : ℝ) / (2 * q - 1)) ∂gaussian₁) ^
      (1 / (2 * (q : ℝ) / (2 * q - 1))) = n ^ (2 * q - 1) := by
    have : ∀ y, |(A + h' 2 y) ^ (2 * q - 1)| ^ (2 * (q : ℝ) / (2 * q - 1)) =
        |A + h' 2 y| ^ (2 * (q : ℝ)) := by
      intro y
      rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hc]
      congr 1; field_simp
    simp_rw [this]
    rw [← nrm_pow hq, ← hn, ← Real.rpow_natCast, ← Real.rpow_mul hn0, ← Real.rpow_natCast, hc]
    congr 1; push_cast; field_simp
  rw [e1] at H
  have H2 : |∫ y, (A + h' 2 y) ^ (2 * q - 1) * h' (2 * m) y ∂gaussian₁| ≤ n ^ (2 * q - 1) * v := by
    refine (abs_integral_le_integral_abs).trans ?_
    simp only [abs_mul]
    exact H
  have H3 : |jA q A m| ≤ n * v := by
    unfold jA pairJ
    rw [abs_div, ← hn, abs_of_nonneg (pow_nonneg hn0 _)]
    refine div_le_of_le_mul₀ (pow_nonneg hn0 _) (mul_nonneg hn0 hv0) (H2.trans (le_of_eq ?_))
    rw [show 2 * q - 1 = (2 * q - 2) + 1 by omega, pow_succ]; ring
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) H3 2

lemma maj_le (c : ℕ → ℕ) (n s : ℕ) (hs : s ≤ n) {b t : ℝ} (hb : 0 ≤ b) (hbt : 1 ≤ b * t) :
    ∑ j ∈ range (n + 1), (if s ≤ j then (c j : ℝ) * b ^ (n - j) else 0) ≤
      b ^ (n - s) * ∑ j ∈ range (n + 1), (if s ≤ j then (c j : ℝ) * t ^ (j - s) else 0) := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  split_ifs with h
  · have e : n - s = (n - j) + (j - s) := by omega
    have h1 : 1 ≤ (b * t) ^ (j - s) := one_le_pow₀ hbt
    have h2 : 0 ≤ (c j : ℝ) * b ^ (n - j) := by positivity
    calc (c j : ℝ) * b ^ (n - j) ≤ (c j : ℝ) * b ^ (n - j) * (b * t) ^ (j - s) :=
          le_mul_of_one_le_right h2 h1
      _ = _ := by rw [e, pow_add, mul_pow]; ring
  · simp

lemma bern {q : ℕ} (hq : 1 ≤ q) {x ψ : ℝ} (hx : 0 < x) (h : x ≤ ψ) :
    q * x ^ (q - 1) * (ψ - x) ≤ ψ ^ q - x ^ q := by
  have h1 : -2 ≤ ψ / x - 1 := by
    have : 0 ≤ ψ / x := div_nonneg (hx.le.trans h) hx.le
    linarith
  have h2 := one_add_mul_le_pow h1 q
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos hx q)] at h2
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have e : (1 + ((r + 1 : ℕ) : ℝ) * (ψ / x - 1)) * x ^ (r + 1) =
      x ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * x ^ (r + 1 - 1) * (ψ - x) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  linarith

end Mldsa.LawG.Num.Kap
