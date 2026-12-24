import Graupel.Keygen.Whole.Proof.Laws.Plan
import Common.Ladder.Proof.Klein
/-! # Key generation: the split of a Gaussian into independent coordinates and a rest -/
noncomputable section
namespace Graupel.Keygen.Whole
open Finset Common Common.Lattice Common.Gauss Matrix
open scoped ENNReal
namespace Split
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M Q S : Matrix ι ι ℝ} {d h w : ι → ℝ}

theorem back (hM : PD M) (x : ι → ℝ) : M *ᵥ M⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hM.isUnit_det, one_mulVec]
theorem form_inv (hM : PD M) (x : ι → ℝ) : form M⁻¹ x = form M (M⁻¹ *ᵥ x) := by rw [form, form, back hM, dotProduct_comm]
theorem pd_inv (hM : PD M) : PD M⁻¹ :=
  ⟨by rw [IsSymm, transpose_nonsing_inv, hM.symm.eq],
    fun x hx => form_inv hM x ▸ hM.pos _ fun e => hx (by rw [← back hM x, e, mulVec_zero])⟩
/-- A bound above on a precision is a bound below on its covariance. -/
theorem le_form_inv (hQ : Good Q d) (x : ι → ℝ) : ∑ i, d i ^ 2 * x i ^ 2 ≤ form Q⁻¹ x := by
  set y : ι → ℝ := fun i => d i ^ 2 * x i
  have a := hQ.pd.nonneg (y - Q⁻¹ *ᵥ x)
  have b := hQ.below y
  have e : ∑ i, y i ^ 2 / d i ^ 2 = ∑ i, d i ^ 2 * x i ^ 2 := sum_congr rfl fun i _ => by
    have := (one_pos.trans_le (hQ.one i)).ne'
    simp only [y]; field_simp
  have e' : y ⬝ᵥ x = ∑ i, d i ^ 2 * x i ^ 2 := sum_congr rfl fun i _ => by simp only [y]; ring
  unfold form at a b ⊢
  rw [mulVec_sub, back hQ.pd, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_symm hQ.pd.symm (Q⁻¹ *ᵥ x) y, back hQ.pd,
    dotProduct_comm (Q⁻¹ *ᵥ x) x] at a
  linarith
/-- A bound below on a covariance is a bound above on its precision. -/
theorem form_inv_le (hM : PD M) {g : ι → ℝ} (hg : ∀ i, 0 < g i) (low : ∀ x, ∑ i, g i * x i ^ 2 ≤ form M x) (x : ι → ℝ) :
    form M⁻¹ x ≤ ∑ i, x i ^ 2 / g i := by
  have b := low (M⁻¹ *ᵥ x)
  rw [← form_inv hM] at b
  have a : 2 * form M⁻¹ x ≤ ∑ i, x i ^ 2 / g i + ∑ i, g i * (M⁻¹ *ᵥ x) i ^ 2 := by
    rw [form, dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    generalize (M⁻¹ *ᵥ x) i = y
    have := hg i
    have e : (x i - g i * y) ^ 2 / g i = x i ^ 2 / g i + g i * y ^ 2 - 2 * (x i * y) := by field_simp; ring
    have : 0 ≤ (x i - g i * y) ^ 2 / g i := by positivity
    linarith
  linarith
/-- The precision of the sum, when the rest has the covariance that is left. -/
theorem oldP_eq (hQ : PD Q) (hh : ∀ i, h i ≠ 0) (hV : PD (Q⁻¹ - diagonal fun i => h i ^ 2)) :
    oldP h (Q⁻¹ - diagonal fun i => h i ^ 2)⁻¹ = Q := by
  set V := Q⁻¹ - diagonal fun i => h i ^ 2 with hV'
  have hU := (sumP_pd hh (pd_inv hV)).isUnit_det
  have e : Q⁻¹ = V + diagonal fun i => h i ^ 2 := by rw [hV', sub_add_cancel]
  have one : (diagonal fun i => h i ^ 2) * diagP h = 1 := by
    rw [diagP, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => mul_one_div_cancel (pow_ne_zero 2 (hh i)))
  have a : (V + diagonal fun i => h i ^ 2) * V⁻¹ = (diagonal fun i => h i ^ 2) * sumP h V⁻¹ := by
    rw [sumP, Matrix.add_mul, Matrix.mul_add, one, mul_nonsing_inv _ hV.isUnit_det]
  have inv : Q⁻¹ * oldP h V⁻¹ = 1 := by
    rw [e, oldP, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ (sumP h V⁻¹),
      show diagP h + V⁻¹ = sumP h V⁻¹ from rfl, mul_nonsing_inv _ hU, Matrix.mul_one, sumP, Matrix.mul_add, one,
      add_sub_cancel_right]
  rw [← Matrix.one_mul (oldP h V⁻¹), ← mul_nonsing_inv _ hQ.isUnit_det, Matrix.mul_assoc, inv, Matrix.mul_one]
/-- The split with a centre in each part. -/
theorem both (hh : ∀ i, 1 ≤ h i) (hS : PD S) (hB : Good (sumP h S) w) (c c' : ι → ℝ) :
    RatioLe (.ofReal (loss w)) (gaussMat (oldP h S) (c + c')) (conv (gaussMat (diagP h) c) (gaussMat S c')) := by
  obtain ⟨hO, le⟩ := oldP_pd (fun i => (one_pos.trans_le (hh i)).ne') hS
  have gS : Good S w := ⟨hS, fun x => le_trans (by rw [form_sumP]; linarith [form_diagP_nonneg h x]) (hB.below x), hB.one⟩
  have fO := (⟨hO, fun x => (le x).trans (gS.below x), hB.one⟩ : Good (oldP h S) w).finite (c + c')
  obtain ⟨lo, hi, -, -, -, band, near⟩ := lattice_band hB
  let m (z : ι → ℤ) : ι → ℝ := c + centreM h S *ᵥ fun i => z i - (c + c') i
  have point (z a : ι → ℤ) : wt (diagP h) c a * wt S c' (z - a) = wt (oldP h S) (c + c') z * wt (sumP h S) (m z) a := by
    have s := complete hS.symm hB.pd.isUnit_det (fun i => z i - (c + c') i) fun i => a i - c i
    have e : (fun i => (((z - a) i : ℤ) : ℝ) - c' i) = (fun i => (z i : ℝ) - (c + c') i) - fun i => a i - c i := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring
    have e' : (fun i => (a i : ℝ) - m z i) = (fun i => (a i : ℝ) - c i) - centreM h S *ᵥ fun i => z i - (c + c') i := by
      funext i; simp only [m, Pi.sub_apply, Pi.add_apply]; ring
    simp only [wt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
      e, e']
    congr 2
    linarith
  refine (ratio_both_of_band (k := lattice (oldP h S) (c + c') * ((lattice (diagP h) c)⁻¹ * (lattice S c')⁻¹))
    (f := fun z => lattice (sumP h S) (m z)) (fun z => ?_) (fun z => near _) band).1
  rw [conv_apply, gaussMat_apply fO, lattice_eq (sumP h S), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [gaussMat_apply ((good_diagP hh).finite c), gaussMat_apply (gS.finite c'), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_mul_mul_comm, point, ← mul_one (_ * _ * _), ← ENNReal.inv_mul_cancel (lattice_ne_zero _ (c + c')) fO]
  ring
/-- Klein's sampler is near its Gaussian. -/
theorem klein_ratio (hS : Good S d) (c : ι → ℝ) : RatioLe (.ofReal (loss d)) (gaussMat S c) (klein S c) := by
  let e := Fintype.equivFin ι
  obtain ⟨lo, h0, ht, h⟩ := klein_band (d := d ∘ e.symm) ⟨hS.pd.submatrix e.symm, hS.below.submatrix e.symm, fun i => hS.one _⟩
  rw [show loss (d ∘ e.symm) = loss d from e.symm.prod_comp fun i => (1 + delta (d i)) / (1 - delta (d i))] at h
  refine ratio_of_band (gaussMat_apply (hS.finite c)) (lattice_eq ..) h0 ht fun z => ?_
  rw [klein, map_comp_equiv, ← wt_equiv e.symm]
  exact h _ _
end Split

theorem splits : Splits := fun ι _ Q d h w v c c' hQ hi => by
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  have hh i := (hi i).1
  have gap i : 0 < d i ^ 2 - h i ^ 2 := lt_of_lt_of_le (by have := (hi i).2.2.1; positivity) (hi i).2.2.2.1
  have low x : ∑ i, (d i ^ 2 - h i ^ 2) * x i ^ 2 ≤ form (Q⁻¹ - diagonal fun i => h i ^ 2) x := by
    have := Split.le_form_inv hQ x
    have e : x ⬝ᵥ (diagonal fun i => h i ^ 2) *ᵥ x = ∑ i, h i ^ 2 * x i ^ 2 :=
      sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    simp only [sub_mul, sum_sub_distrib]
    unfold form at this ⊢
    rw [sub_mulVec, dotProduct_sub, e]; linarith
  have hV : PD (Q⁻¹ - diagonal fun i => h i ^ 2) := ⟨(Split.pd_inv hQ.pd).symm.sub (isSymm_diagonal _), fun x hx => by
    obtain ⟨i, hx⟩ := Function.ne_iff.1 hx
    refine lt_of_lt_of_le (sum_pos' (fun j _ => mul_nonneg (gap j).le (sq_nonneg _)) ⟨i, mem_univ _, ?_⟩) (low x)
    exact mul_pos (gap i) (sq_pos_of_ne_zero hx)⟩
  have hS := Split.pd_inv hV
  have up := Split.form_inv_le hV gap low
  have h0 i : h i ≠ 0 := (one_pos.trans_le (hh i)).ne'
  have gv : Good _ v := ⟨hS, fun x => (up x).trans (sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _)
    (by have := (hi i).2.2.1; positivity) (hi i).2.2.2.1), fun i => (hi i).2.2.1⟩
  have gw : Good (sumP h _) w := ⟨sumP_pd h0 hS, fun x => by
    rw [form_sumP, form_diagP]
    refine (add_le_add_right (up x) _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have k : 1 / h i ^ 2 + 1 / (d i ^ 2 - h i ^ 2) ≤ 1 / w i ^ 2 := by
      have := gap i; have := hh i; have := (hi i).2.1
      rw [div_add_div _ _ (by positivity) (gap i).ne', div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(hi i).2.2.2.2]
    simpa only [mul_add, mul_one_div] using mul_le_mul_of_nonneg_left k (sq_nonneg (x i)), fun i => (hi i).2.1⟩
  have one := Split.both hh hS gw c c'
  rw [Split.oldP_eq hQ.pd h0 hV, gaussMat_diagP hh (indep_apply _)] at one
  rw [ENNReal.ofReal_mul (loss_pos gw.one).le]
  simpa only [one_mul, rest] using one.trans ((RatioLe.refl _).conv (Split.klein_ratio gv c'))
end Graupel.Keygen.Whole
