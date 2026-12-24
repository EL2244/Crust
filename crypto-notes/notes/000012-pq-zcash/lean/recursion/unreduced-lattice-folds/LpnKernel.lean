import Mathlib
open Finset

namespace SyndromeLossScalars
/-- Scalars: p = (1-th)/(2-th) has 1-2p = th(1-p) = th/(2-th) = L^(-1/w), L = ((2-th)/th)^w. -/
theorem loss_scalar_identities (th : ℝ) (h1 : th ≤ 1) :
    1 - 2 * ((1 - th) / (2 - th)) = th * (1 - (1 - th) / (2 - th)) ∧
    1 - 2 * ((1 - th) / (2 - th)) = th / (2 - th) := by
  have : 2 - th ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

/-- product of the three kernels th^(d/2), (1-2p)^m (1-p)^(d/2) and the filter on both
sides is 1/L, L = ((2-th)/th)^w, whenever |e| + |e'| = 2m + d, |e|,|e'| ≤ w; d = 0 is the uniform case. -/
theorem kernel_product_inv_loss (th : ℝ) (h0 : 0 < th) (h1 : th ≤ 1) (w m d e e' : ℕ) (he : e ≤ w) (he' : e' ≤ w)
    (h : e + e' = 2 * m + d) :
    let p := (1 - th) / (2 - th)
    √th ^ d * ((1 - 2 * p) ^ m * √(1 - p) ^ d) * (√(1 - 2 * p) ^ (w - e) * √(1 - 2 * p) ^ (w - e'))
      = (((2 - th) / th) ^ w)⁻¹ := by
  intro p
  obtain ⟨a, b⟩ := loss_scalar_identities th h1
  have hp : 0 ≤ 1 - 2 * p := by rw [b]; exact div_nonneg h0.le (by linarith)
  have s1 : √th * √(1 - p) = √(1 - 2 * p) := by rw [← Real.sqrt_mul h0.le, a]
  set r := √(1 - 2 * p) with hr
  have s2 : 1 - 2 * p = r ^ 2 := (Real.sq_sqrt hp).symm
  rw [← inv_pow, inv_div, ← b]
  change _ = (1 - 2 * p) ^ w
  rw [s2]
  calc _ = (√th * √(1 - p)) ^ d * (r ^ 2) ^ m * r ^ (w - e) * r ^ (w - e') := by ring
    _ = r ^ (d + 2 * m + (w - e) + (w - e')) := by rw [s1]; ring
    _ = _ := by rw [← pow_mul]; congr 1; omega

/-- one coordinate: E(-1)^eta = 1-2mu = sqrt th, th = (1-2mu)^2. -/
example (mu : ℝ) (h : mu < 1 / 2) : (1 - mu) * 1 + mu * (-1) = √((1 - 2 * mu) ^ 2) := by
  rw [Real.sqrt_sq (by linarith)]; ring

/-- L ≤ T^(1-mu) for L = ((2-th)/th)^w, th = (1-2mu)^2, T = exp(8 mu w/(1-2mu)). -/
theorem loss_exp_bound (mu : ℝ) (h0 : 0 ≤ mu) (h1 : mu < 1 / 2) (w : ℕ) :
    ((2 - (1 - 2 * mu) ^ 2) / (1 - 2 * mu) ^ 2) ^ w
      ≤ Real.exp (8 * mu * w / (1 - 2 * mu)) ^ (1 - mu) := by
  have hy : 0 < 1 - 2 * mu := by linarith
  set t := 2 * mu / (1 - 2 * mu) with ht
  have e : 8 * mu * w / (1 - 2 * mu) * (1 - mu) = w * (4 * mu + (t + t)) := by
    have h : t * (1 - 2 * mu) = 2 * mu := div_mul_cancel₀ _ hy.ne'
    rw [show 8 * mu * w / (1 - 2 * mu) = 4 * w * t by rw [ht]; ring]
    linear_combination (2 * w : ℝ) * h
  rw [← Real.exp_mul, e, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (div_nonneg (by nlinarith) (by positivity)) ?_ _
  have h2 : 1 / (1 - 2 * mu) ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    have e2 : t + 1 = 1 / (1 - 2 * mu) := by rw [ht]; field_simp; ring
    linarith
  have h3 : 2 - (1 - 2 * mu) ^ 2 ≤ Real.exp (4 * mu) := by
    have := Real.add_one_le_exp (4 * mu); nlinarith
  rw [Real.exp_add, Real.exp_add]
  calc _ = (2 - (1 - 2 * mu) ^ 2) * (1 / (1 - 2 * mu) * (1 / (1 - 2 * mu))) := by field_simp
    _ ≤ _ := by gcongr
end SyndromeLossScalars
#print axioms SyndromeLossScalars.loss_scalar_identities
#print axioms SyndromeLossScalars.kernel_product_inv_loss
#print axioms SyndromeLossScalars.loss_exp_bound
