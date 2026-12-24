import MoulinTracked.Proof.Lines35.LiebGen

open Finset

namespace MoulinTracked.Proof.Lines35.Lieb

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Khin

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ} {R : Finset ι}

lemma beta_of_mgf (hU : Flat U) {K : ℕ} {θ m B : ℝ} (hm : ∀ y, 0 ≤ y → y ≤ 1 → y ^ K * Real.exp (-(θ * y)) ≤ m)
    (hB : avg (fun η => Real.exp (θ * wn U R η)) ≤ B) : betaS U R K ≤ B * m := by
  have m0 : 0 ≤ m := le_trans (by positivity) (hm 1 zero_le_one le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB m0)
  rw [mul_comm, ← avg_mul]
  refine avg_mono fun η => ?_
  have h := mul_le_mul_of_nonneg_right (hm _ (wn_nonneg R η) (wn_le_one hU R η)) (Real.exp_pos (θ * wn U R η)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h

lemma m_peak {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 < θ) (y : ℝ) (h0 : 0 ≤ y) (_ : y ≤ 1) :
    y ^ K * Real.exp (-(θ * y)) ≤ ((K : ℝ) / (Real.exp 1 * θ)) ^ K := by
  have h := mul_le_mul_of_nonneg_right (pow_le_exp h0 hθ hK) (Real.exp_pos (-(θ * y))).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h

theorem beta_rat_peak (hU : Flat U) (hR : R.Nonempty) {s n K : ℕ} (hs : R.card ≤ s) (hn : 0 < n)
    (hsn : s * n ≤ Fintype.card ι) (hK : 1 ≤ K) {v σ : ℝ} (hv : 0 < v) (hσ : Real.exp v ≤ σ) :
    betaS U R K ≤ 2 * s * ((σ + σ⁻¹) / 2) ^ n * ((K : ℝ) / (2718 / 1000 * (n * v))) ^ K := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : 1 ≤ Real.exp v := Real.one_le_exp hv.le
  have hc : Real.cosh v ≤ (σ + σ⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have : σ + σ⁻¹ - (Real.exp v + (Real.exp v)⁻¹) = (σ - Real.exp v) * (σ * Real.exp v - 1) / (σ * Real.exp v) := by
      have : σ ≠ 0 := by linarith
      field_simp; ring
    have h0 : 0 ≤ (σ - Real.exp v) * (σ * Real.exp v - 1) / (σ * Real.exp v) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by nlinarith)
    linarith
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have := Real.cosh_pos v
  have σ0 : 0 < σ := by linarith
  refine (beta_of_mgf hU (m_peak hK (mul_pos n0 hv)) (mgf_nat hU hR hs hn hsn hv.le)).trans ?_
  gcongr

end MoulinTracked.Proof.Lines35.Lieb
