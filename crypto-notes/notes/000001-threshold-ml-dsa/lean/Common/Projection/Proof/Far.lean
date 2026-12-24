import Common.Projection.Proof.Jacobi

/-! # The case s >= 2 with s u^2 = b^2. Since (cos^2 t)^s <= sum_k exp(-s (t + k pi)^2), for each k the sum over n of
c_n exp(-s (pi n u/Q + k pi)^2) is a shifted Gaussian, at most sqrt(2/7) exp(-(2/7) pi^2 s k^2) J with
J = sum_j exp(-5 Q^2 j^2/(7 b^2)). Summing over k gives at most sqrt(2/7) J (1 + 2 exp(-5.5)/(1 - exp(-5.5))) <= 0.5392. -/

open scoped BigOperators Real ENNReal

namespace Common.Projection

lemma shift_sum {Q b u s : ℝ} (hb : 0 < b) (hQ : 0 < Q) (hs : 0 < s) (hsu : s * u ^ 2 = b ^ 2) (k : ℤ) :
    Summable (fun n : ℤ => cf (sc b) Q n * Real.exp (-s * (π * n * u / Q + k * π) ^ 2)) ∧
    ∑' n : ℤ, cf (sc b) Q n * Real.exp (-s * (π * n * u / Q + k * π) ^ 2) ≤
      Real.sqrt (2 / 7) * Real.exp (-(2 / 7 * π ^ 2 * s) * (k : ℝ) ^ 2) *
        ∑' j : ℤ, Real.exp (-(5 * Q ^ 2 / (7 * b ^ 2)) * (j : ℝ) ^ 2) := by
  set A := 7 * π * b ^ 2 / (5 * Q ^ 2) with hA
  set B := -(s * π * u * k / Q) with hB
  set C := -(s * π ^ 2 * k ^ 2) with hC
  set K0 := Real.sqrt (π / sc b) / Q with hK0
  have hApos : 0 < A := by positivity
  have hterm : ∀ n : ℤ, cf (sc b) Q n * Real.exp (-s * (π * n * u / Q + k * π) ^ 2) =
      K0 * Real.exp C * Real.exp (-π * A * (n : ℝ) ^ 2 + 2 * π * B * n) := by
    intro n
    unfold cf
    conv_lhs => rw [mul_assoc, ← Real.exp_add]
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    congr 2
    have e1 : s * (π * n * u / Q + k * π) ^ 2 =
        π ^ 2 * (n : ℝ) ^ 2 * (s * u ^ 2) / Q ^ 2 + 2 * s * π ^ 2 * n * u * k / Q + s * π ^ 2 * k ^ 2 := by
      field_simp; ring
    rw [neg_mul, e1, hsu, hA, hB, hC]; unfold sc
    field_simp; ring
  have hg := gauss_shift_le A B hApos
  have hs1 : Summable (fun n : ℤ => cf (sc b) Q n * Real.exp (-s * (π * n * u / Q + k * π) ^ 2)) := by
    simp_rw [hterm]; exact hg.1.mul_left _
  refine ⟨hs1, ?_⟩
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hK0nn : 0 ≤ K0 * Real.exp C := by positivity
  refine (mul_le_mul_of_nonneg_left hg.2 hK0nn).trans (le_of_eq ?_)
  -- the three identities
  have i3 : π / A = 5 * Q ^ 2 / (7 * b ^ 2) := by rw [hA]; field_simp
  have i2 : C + π * B ^ 2 / A = -(2 / 7 * π ^ 2 * s) * (k : ℝ) ^ 2 := by
    have e2 : π * B ^ 2 / A = 5 * π ^ 2 * (k : ℝ) ^ 2 * s * (s * u ^ 2) / (7 * b ^ 2) := by
      rw [hA, hB]; field_simp
    rw [e2, hsu, hC]; field_simp; ring
  have i1 : K0 * (A ^ (1 / 2 : ℝ))⁻¹ = Real.sqrt (2 / 7) := by
    rw [← Real.sqrt_eq_rpow]
    have h0 : 0 ≤ K0 * (Real.sqrt A)⁻¹ := by positivity
    have hsq : (K0 * (Real.sqrt A)⁻¹) ^ 2 = 2 / 7 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hApos.le, hK0, div_pow, Real.sq_sqrt (by unfold sc; positivity), hA]
      unfold sc; field_simp
    rw [← hsq, Real.sqrt_sq h0]
  rw [i3]
  calc K0 * Real.exp C * ((A ^ (1 / 2 : ℝ))⁻¹ * Real.exp (π * B ^ 2 / A) *
        ∑' j : ℤ, Real.exp (-(5 * Q ^ 2 / (7 * b ^ 2)) * (j : ℝ) ^ 2))
      = (K0 * (A ^ (1 / 2 : ℝ))⁻¹) * Real.exp (C + π * B ^ 2 / A) *
        ∑' j : ℤ, Real.exp (-(5 * Q ^ 2 / (7 * b ^ 2)) * (j : ℝ) ^ 2) := by rw [Real.exp_add]; ring
    _ = _ := by rw [i1, i2]

end Common.Projection
