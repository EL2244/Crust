import Ml87.Glaze.Common.Tools.LatticeSplit
-- A copy of `Common.Tools.LatticeImage`, cut to what is used here, with no constant changed.
/-! # Ratios in a band, and Gaussians of diagonal precision -/
noncomputable section
namespace Common.Lattice
open Finset Matrix Common.Gauss
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If the ratio of two masses is a constant times a number in a band, the width of the band bounds it both ways. -/
theorem ratio_both_of_band {α : Type} {p p' : PMF α} {k lo hi L : ℝ≥0∞} {f : α → ℝ≥0∞} (e : ∀ z, p' z = p z * (k * f z))
    (h : ∀ z, lo ≤ f z ∧ f z ≤ hi) (band : L * lo = hi) : RatioLe L p p' ∧ RatioLe L p' p := by
  have total (a : ℝ≥0∞) : ∑' z, p z * a = a := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  have up : 1 ≤ k * hi := by
    rw [← total (k * hi), ← p'.tsum_coe]
    exact ENNReal.tsum_le_tsum fun z => (e z).trans_le (by gcongr; exact (h z).2)
  have down : k * lo ≤ 1 := by
    rw [← total (k * lo), ← p'.tsum_coe]
    exact ENNReal.tsum_le_tsum fun z => le_of_le_of_eq (by gcongr; exact (h z).1) (e z).symm
  refine ⟨fun z => ?_, fun z => ?_⟩
  · calc p z ≤ p z * (k * hi) := le_mul_of_one_le_right' up
      _ = L * (p z * (k * lo)) := by rw [← band]; ring
      _ ≤ L * p' z := by rw [e]; gcongr; exact (h z).1
  · calc p' z ≤ p z * (k * hi) := by rw [e]; gcongr; exact (h z).2
      _ = L * p z * (k * lo) := by rw [← band]; ring
      _ ≤ L * p z := mul_le_of_le_one_right' down

/-- A diagonal precision gives independent coordinates. -/
theorem gaussMat_diagP {h c : ι → ℝ} (hh : ∀ i, 1 ≤ h i) {p : PMF (ι → ℤ)} (hp : ∀ z, p z = ∏ i, gauss (h i) (c i) (z i)) :
    gaussMat (diagP h) c = p := by
  have h0 (i) : h i ≠ 0 := (one_pos.trans_le (hh i)).ne'
  have mass (z : ι → ℤ) : p z = wt (diagP h) c z * ∏ i, ENNReal.ofReal (theta (h i) (c i))⁻¹ := by
    have e : Real.exp (-form (diagP h) (fun i => z i - c i) / 2) = ∏ i, rho (h i) (z i - c i) := by
      simp only [form_diagP, rho, ← Real.exp_sum, neg_div, sum_div, sum_neg_distrib]
      exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => by ring))
    rw [hp, wt, e, ENNReal.ofReal_prod_of_nonneg fun i _ => (rho_pos _ _).le, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [gauss_apply (h0 i), div_eq_mul_inv, ENNReal.ofReal_mul (rho_pos _ _).le]
  have one : (∏ i, ENNReal.ofReal (theta (h i) (c i))⁻¹) * lattice (diagP h) c = 1 := by
    rw [mul_comm, lattice_eq, ← ENNReal.tsum_mul_right, ← p.tsum_coe]
    exact tsum_congr fun z => (mass z).symm
  ext z
  rw [gaussMat_apply ((good_diagP hh).finite c), mass, ENNReal.eq_inv_of_mul_eq_one_left one, div_eq_mul_inv]

theorem form_const (h : ℝ) (x : ι → ℝ) : form (diagP fun _ => h) x = x ⬝ᵥ x / h ^ 2 := by
  simp only [form_diagP, dotProduct, sum_div, sq]

end Common.Lattice
