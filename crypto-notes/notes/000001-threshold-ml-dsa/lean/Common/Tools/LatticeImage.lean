import Common.Tools.LatticeSplit
/-! # A Gaussian vector as the sum of a wide part and the image of a narrow part -/
noncomputable section
namespace Common.Lattice
open Finset Matrix Common.Gauss
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The distribution of `v + N e` for independent `v` from `p` and `e` from `p'`. -/
def plusImage (N : Matrix ι ι ℤ) (p p' : PMF (ι → ℤ)) : PMF (ι → ℤ) := p.bind fun v => p'.map fun e => v + N *ᵥ e

theorem plusImage_apply (N : Matrix ι ι ℤ) (p p' : PMF (ι → ℤ)) (z : ι → ℤ) :
    plusImage N p p' z = ∑' e, p' e * p (z - N *ᵥ e) := by
  have swap : plusImage N p p' = p'.bind fun e => p.map fun v => v + N *ᵥ e :=
    PMF.bind_comm p p' fun v e => PMF.pure (v + N *ᵥ e)
  rw [swap, PMF.bind_apply]
  refine tsum_congr fun e => congrArg _ ?_
  rw [PMF.map_apply, tsum_eq_single (z - N *ᵥ e)]
  · simp
  · exact fun v hv => if_neg fun h => hv (by rw [h, add_sub_cancel_right])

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

/-- A completed square gives the ratio. Here `S` is the precision of `e` given the sum `v + N e`. -/
theorem ratio_of_square {N : Matrix ι ι ℤ} {H S C P M : Matrix ι ι ℝ} {w c : ι → ℝ}
    (square : ∀ x y, form H y + form C (x - real N *ᵥ y) = form P x + form S (y - M *ᵥ x))
    (hS : Good S w) (hH : lattice H 0 ≠ ⊤) (hC : lattice C c ≠ ⊤) (hP : lattice P c ≠ ⊤) :
    RatioLe (.ofReal (loss w)) (gaussMat P c) (plusImage N (gaussMat C c) (gaussMat H 0)) ∧
      RatioLe (.ofReal (loss w)) (plusImage N (gaussMat C c) (gaussMat H 0)) (gaussMat P c) := by
  obtain ⟨lo, hi, -, -, -, band, h⟩ := lattice_band hS
  have point (z e : ι → ℤ) : wt H 0 e * wt C c (z - N *ᵥ e) = wt P c z * wt S (M *ᵥ fun i => z i - c i) e := by
    have s := square (fun i => z i - c i) fun i => e i
    have e1 : (fun i => ((e i : ℤ) : ℝ) - (0 : ι → ℝ) i) = fun i => (e i : ℝ) := by funext i; simp
    have e2 : (fun i => (((z - N *ᵥ e) i : ℤ) : ℝ) - c i) = (fun i => (z i : ℝ) - c i) - real N *ᵥ fun i => (e i : ℝ) := by
      rw [← cast_mulVec]; funext i; simp only [Pi.sub_apply, Int.cast_sub]; ring
    simp only [wt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add, e1, e2]
    congr 2
    have e3 : (fun i => ((e i : ℤ) : ℝ) - (M *ᵥ fun i => z i - c i) i) = (fun i => (e i : ℝ)) - M *ᵥ fun i => z i - c i := rfl
    rw [e3]
    linarith
  refine ratio_both_of_band (k := lattice P c * ((lattice H 0)⁻¹ * (lattice C c)⁻¹))
    (f := fun z => lattice S (M *ᵥ fun i => z i - c i)) (fun z => ?_) (fun z => h _) band
  rw [plusImage_apply, gaussMat_apply hP, lattice_eq S, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  rw [gaussMat_apply hH, gaussMat_apply hC, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, point,
    ← mul_one (_ * _ * _), ← ENNReal.inv_mul_cancel (lattice_ne_zero P c) hP]
  ring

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

theorem two_dot_le {a : ℝ} (ha : 0 < a) (t g : ι → ℝ) : 2 * (t ⬝ᵥ g) ≤ t ⬝ᵥ t / a + a * (g ⬝ᵥ g) := by
  simp only [dotProduct, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have : 0 ≤ (t i - a * g i) ^ 2 / a := by positivity
  have e : (t i - a * g i) ^ 2 / a = t i * t i / a + a * (g i * g i) - 2 * (t i * g i) := by field_simp; ring
  linarith
theorem form_const (h : ℝ) (x : ι → ℝ) : form (diagP fun _ => h) x = x ⬝ᵥ x / h ^ 2 := by
  simp only [form_diagP, dotProduct, sum_div, sq]

/-- **The split through an integer matrix.** Let `N` stretch no vector by more than `σ / d`, and let `1 ≤ h < d`. Then
independent Gaussian coordinates of width `σ` are, up to the factor `loss w` either way, the sum `v + N e` of a
Gaussian `v` of covariance `σ² - h² N Nᵀ` and independent coordinates `e` of width `h`. The width `w` of `e` given the sum
may be taken up to `h √(d² - h²) / d`. -/
theorem image_split {N : Matrix ι ι ℤ} {σ h d w : ℝ} (hσ : 1 ≤ σ) (hh : 1 ≤ h) (hd : h < d) (hw : 1 ≤ w)
    (norm : ∀ y, d ^ 2 * ((real N)ᵀ *ᵥ y ⬝ᵥ (real N)ᵀ *ᵥ y) ≤ σ ^ 2 * (y ⬝ᵥ y)) (room : d ^ 2 ≤ σ ^ 2 * (d ^ 2 - h ^ 2))
    (width : w ^ 2 * d ^ 2 ≤ h ^ 2 * (d ^ 2 - h ^ 2)) (c : ι → ℝ) :
    let sum := plusImage N (gaussMat (σ ^ 2 • (1 : Matrix ι ι ℝ) - h ^ 2 • (real N * (real N)ᵀ))⁻¹ c) (gaussMat (diagP fun _ => h) 0)
    RatioLe (.ofReal (loss fun _ : ι => w)) (gaussMat (diagP fun _ => σ) c) sum ∧
      RatioLe (.ofReal (loss fun _ : ι => w)) sum (gaussMat (diagP fun _ => σ) c) := by
  set T := real N
  set V := σ ^ 2 • (1 : Matrix ι ι ℝ) - h ^ 2 • (T * Tᵀ) with hV
  have h0 : 0 < h := by linarith
  have σ0 : 0 < σ := by linarith
  have d0 : 0 < d ^ 2 := by have : 0 < d := by linarith
                            positivity
  have gap : 0 < d ^ 2 - h ^ 2 := by nlinarith
  have sq0 (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
  have turn (x y : ι → ℝ) : x ⬝ᵥ T *ᵥ y = y ⬝ᵥ Tᵀ *ᵥ x := by rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have Vx (x : ι → ℝ) : V *ᵥ x = σ ^ 2 • x - h ^ 2 • T *ᵥ Tᵀ *ᵥ x := by
    rw [hV, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]
  have fV (x : ι → ℝ) : form V x = σ ^ 2 * (x ⬝ᵥ x) - h ^ 2 * (Tᵀ *ᵥ x ⬝ᵥ Tᵀ *ᵥ x) := by
    rw [form, Vx, dotProduct_sub, dotProduct_smul, dotProduct_smul, turn, smul_eq_mul, smul_eq_mul]
  have low (x : ι → ℝ) : x ⬝ᵥ x ≤ form V x := by
    refine le_of_mul_le_mul_left ?_ d0
    have := mul_le_mul_of_nonneg_left (norm x) (sq_nonneg h)
    have := mul_le_mul_of_nonneg_right room (sq0 x)
    rw [fV]; nlinarith
  have sV : V.IsSymm := by simp [hV, IsSymm, transpose_sub, transpose_smul, transpose_mul]
  have pV : PD V := ⟨sV, fun x hx => lt_of_lt_of_le (lt_of_le_of_ne (sq0 x) fun e => hx (dotProduct_self_eq_zero.1 e.symm)) (low x)⟩
  have back (x : ι → ℝ) : V *ᵥ V⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ pV.isUnit_det, one_mulVec]
  have forth (x : ι → ℝ) : V⁻¹ *ᵥ V *ᵥ x = x := by rw [mulVec_mulVec, nonsing_inv_mul _ pV.isUnit_det, one_mulVec]
  have sC : (V⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, sV.eq]
  have fC (x : ι → ℝ) : form V⁻¹ x = form V (V⁻¹ *ᵥ x) := by rw [form, form, back, dotProduct_comm]
  have pC : PD V⁻¹ := ⟨sC, fun x hx => fC x ▸ pV.pos _ fun e => hx (by rw [← back x, e, mulVec_zero])⟩
  have gC : Good V⁻¹ fun _ => 1 := ⟨pC, fun x => by
    have a := two_dot_le one_pos x (V⁻¹ *ᵥ x)
    have b := low (V⁻¹ *ᵥ x)
    have e : ∑ i, x i ^ 2 / 1 ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [← fC] at b
    rw [e]; unfold form at b ⊢; linarith, fun _ => le_rfl⟩
  have fS (t : ι → ℝ) : form (sumP (fun _ => h) (Tᵀ * V⁻¹ * T)) t = t ⬝ᵥ t / h ^ 2 + form V⁻¹ (T *ᵥ t) := by
    rw [form_sumP, form_const, form_mulVec]
  have gS : Good (sumP (fun _ => h) (Tᵀ * V⁻¹ * T)) fun _ => w := by
    refine ⟨⟨(diagP_symm _).add (by simp [IsSymm, transpose_mul, sC.eq, Matrix.mul_assoc]), fun t ht => ?_⟩, fun t => ?_,
      fun _ => hw⟩
    · rw [fS, ← form_const]
      exact add_pos_of_pos_of_nonneg (form_diagP_pos (fun _ => h0.ne') ht) (pC.nonneg _)
    · have a := two_dot_le gap t (Tᵀ *ᵥ V⁻¹ *ᵥ T *ᵥ t)
      have b := norm (V⁻¹ *ᵥ T *ᵥ t)
      have e := (fC (T *ᵥ t)).trans (fV _)
      have f : form V⁻¹ (T *ᵥ t) = t ⬝ᵥ Tᵀ *ᵥ V⁻¹ *ᵥ T *ᵥ t := by rw [form, dotProduct_comm, turn]
      have k : 1 / h ^ 2 + 1 / (d ^ 2 - h ^ 2) ≤ 1 / w ^ 2 := by
        rw [div_add_div _ _ (by positivity) gap.ne', div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have := mul_le_mul_of_nonneg_left k (sq0 t)
      rw [fS, ← form_diagP, form_const]
      simp only [mul_add, mul_one_div] at this
      linarith
  refine ratio_of_square (M := (h ^ 2 / σ ^ 2) • Tᵀ) (fun x y => ?_) gS ((good_diagP fun _ => hh).finite 0) (gC.finite c)
    ((good_diagP fun _ => hσ).finite c)
  obtain ⟨t, rfl⟩ : ∃ t, y = t + (h ^ 2 / σ ^ 2) • Tᵀ *ᵥ x := ⟨_, (sub_add_cancel ..).symm⟩
  have e : x - T *ᵥ (t + (h ^ 2 / σ ^ 2) • Tᵀ *ᵥ x) = V *ᵥ ((σ ^ 2)⁻¹ • x) - T *ᵥ t := by
    rw [mulVec_smul, Vx, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, mulVec_add, mulVec_smul,
      div_eq_inv_mul]
    abel
  have cross : form V⁻¹ (V *ᵥ ((σ ^ 2)⁻¹ • x) - T *ᵥ t) =
      form V ((σ ^ 2)⁻¹ • x) - 2 * ((σ ^ 2)⁻¹ * (t ⬝ᵥ Tᵀ *ᵥ x)) + form V⁻¹ (T *ᵥ t) := by
    have u : (V *ᵥ ((σ ^ 2)⁻¹ • x)) ⬝ᵥ V⁻¹ *ᵥ T *ᵥ t = (σ ^ 2)⁻¹ * (t ⬝ᵥ Tᵀ *ᵥ x) := by
      rw [dot_symm sC, forth, dotProduct_smul, smul_eq_mul, dotProduct_comm, turn]
    unfold form
    rw [mulVec_sub, forth, sub_dotProduct, dotProduct_sub, dotProduct_sub, u, dotProduct_comm (V *ᵥ _),
      dotProduct_smul (σ ^ 2)⁻¹ (T *ᵥ t), smul_eq_mul, dotProduct_comm (T *ᵥ t) x, turn]
    ring
  rw [smul_mulVec, add_sub_cancel_right, e, cross, fS, form_const, form_const, fV]
  simp only [mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (Tᵀ *ᵥ x) t]
  field_simp
  ring
end Common.Lattice
