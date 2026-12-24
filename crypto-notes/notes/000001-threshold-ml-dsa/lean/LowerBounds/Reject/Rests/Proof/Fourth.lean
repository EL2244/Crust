import LowerBounds.Reject.Rests.Proof.Defs
import LowerBounds.Reject.Masked.Proof.Laplace
import LowerBounds.Reject.Masked.Proof.SoundPoly
/-! # Moments and upper tails of the squared length of a linear image -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

namespace Fourth

/-- A polynomial of degree 4 times the transform of a standard normal. -/
def wave (a b c d e : ℝ) (t : ℝ) : ℝ := (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) * exp (t ^ 2 / 2)

theorem step (a b c d : ℝ) : deriv (wave a b c d 0) = wave b (a + 2 * c) (b + 3 * d) c d := by
  ext t
  have h1 := (((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).add
    ((hasDerivAt_pow 3 t).const_mul d)).add ((hasDerivAt_pow 4 t).const_mul 0)
  refine ((h1.mul ((hasDerivAt_pow 2 t).div_const 2).exp).congr_deriv ?_).deriv
  simp only [Pi.add_apply, wave]
  push_cast; ring

theorem moments : ∫ w, w ^ 2 ∂gaussianReal 0 1 = 1 ∧ ∫ w, w ^ 3 ∂gaussianReal 0 1 = 0 ∧ ∫ w, w ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := fun n => iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp) n
  have e : mgf id (gaussianReal 0 1) = wave 1 0 0 0 0 := by
    rw [mgf_id_gaussianReal]; ext t; simp [wave]
  simp only [e, Pi.pow_apply, id] at h
  refine ⟨(h 2).symm.trans ?_, (h 3).symm.trans ?_, (h 4).symm.trans ?_⟩ <;>
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, step, mul_zero, add_zero] <;> norm_num [wave]

theorem int_pow (k : ℕ) : Integrable (fun w : ℝ => w ^ k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) k

/-- One axis. -/
theorem axis (c l : ℝ) : MemLp (fun w : ℝ => 2 * c * w + l * w ^ 2) 2 (gaussianReal 0 1) ∧
    ∫ w, 2 * c * w + l * w ^ 2 ∂gaussianReal 0 1 = l ∧
    Var[fun w : ℝ => 2 * c * w + l * w ^ 2; gaussianReal 0 1] = 4 * c ^ 2 + 2 * l ^ 2 := by
  have e : ∀ w : ℝ, (2 * c * w + l * w ^ 2) ^ 2 = 4 * c ^ 2 * w ^ 2 + 4 * c * l * w ^ 3 + l ^ 2 * w ^ 4 := fun w => by ring
  have i23 : Integrable (fun w : ℝ => 4 * c ^ 2 * w ^ 2 + 4 * c * l * w ^ 3) (gaussianReal 0 1) :=
    ((int_pow 2).const_mul _).add ((int_pow 3).const_mul _)
  have h2 : MemLp (fun w : ℝ => 2 * c * w + l * w ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simp_rw [e]
    exact i23.add ((int_pow 4).const_mul _)
  have m : ∫ w, 2 * c * w + l * w ^ 2 ∂gaussianReal 0 1 = l := by
    rw [integral_add (by simpa using (int_pow 1).const_mul (2 * c)) ((int_pow 2).const_mul _), integral_const_mul,
      integral_const_mul, integral_id_gaussianReal, moments.1]; ring
  refine ⟨h2, m, ?_⟩
  rw [variance_eq_sub h2, m]
  simp only [Pi.pow_apply, e]
  rw [integral_add i23 ((int_pow 4).const_mul _), integral_add ((int_pow 2).const_mul _) ((int_pow 3).const_mul _)]
  simp only [integral_const_mul, moments.1, moments.2.1, moments.2.2]; ring

end Fourth

theorem adjoint_le {α γ : Type} [Fintype α] [Fintype γ] {L : Euc α →L[ℝ] Euc γ} {l : ℝ} (h0 : 0 ≤ l)
    (hl : ∀ x, ‖L x‖ ^ 2 ≤ l * ‖x‖ ^ 2) (d : Euc γ) : ‖L.adjoint d‖ ^ 2 ≤ l * ‖d‖ ^ 2 := by
  have h1 : ‖L.adjoint d‖ ^ 2 ≤ ‖d‖ * ‖L (L.adjoint d)‖ := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]; exact real_inner_le_norm _ _
  rcases (sq_nonneg ‖L.adjoint d‖).eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) h1 2, mul_le_mul_of_nonneg_left (hl (L.adjoint d)) (sq_nonneg ‖d‖)]

theorem fourth_holds : Fourth := by
  intro α γ _ _ L d l hl0 hl
  obtain ⟨b, hb, hs⟩ := exists_axes L
  set X : α → ℝ → ℝ := fun i w => 2 * ⟪d, L (b i)⟫_ℝ * w + ‖L (b i)‖ ^ 2 * w ^ 2 with hX
  have hsum : ∀ x : α → ℝ, ‖d + L (∑ i, x i • b i)‖ ^ 2 = ‖d‖ ^ 2 + ∑ i, X i (x i) := fun x => by
    rw [norm_add_sq_real, Sound.norm_sq_axes L b hb, map_sum, inner_sum, mul_sum, add_assoc, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [map_smul, real_inner_smul_right, b.orthonormal.inner_right_fintype]; ring
  have hφ : MeasurePreserving (fun x : α → ℝ => ∑ i, x i • b i) (Measure.pi fun _ => gaussianReal 0 1) (normal α) :=
    ⟨by fun_prop, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hev : ∀ i : α, MeasurePreserving (Function.eval i) (Measure.pi fun _ : α => gaussianReal 0 1) (gaussianReal 0 1) :=
    fun i => measurePreserving_eval _ i
  have ax := fun i => Fourth.axis ⟪d, L (b i)⟫_ℝ (‖L (b i)‖ ^ 2)
  have h2 : ∀ i, MemLp (fun x : α → ℝ => X i (x i)) 2 (Measure.pi fun _ => gaussianReal 0 1) := fun i =>
    (ax i).1.comp_measurePreserving (hev i)
  have hm : Measurable fun y => ‖d + L y‖ ^ 2 := by fun_prop
  have S2 : MemLp (fun x : α → ℝ => ∑ i, X i (x i)) 2 (Measure.pi fun _ => gaussianReal 0 1) :=
    memLp_finsetSum _ fun i _ => h2 i
  have all : MemLp (fun y => ‖d + L y‖ ^ 2) 2 (normal α) := by
    rw [← hφ.map_eq, memLp_map_measure_iff hm.aestronglyMeasurable hφ.aemeasurable]
    simp only [Function.comp_def, hsum]
    have := (memLp_const (‖d‖ ^ 2)).add S2
    exact this
  have mean : ∫ y, ‖d + L y‖ ^ 2 ∂normal α = ‖d‖ ^ 2 + frob L := by
    rw [← hφ.map_eq, integral_map hφ.aemeasurable hm.aestronglyMeasurable]
    simp only [hsum]
    rw [integral_add (integrable_const _) (S2.integrable one_le_two), integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two,
      ← hs]
    simp only [integral_const, probReal_univ, one_smul]
    refine congrArg _ (sum_congr rfl fun i _ => Eq.trans ?_ (ax i).2.1)
    have := integral_map (hev i).aemeasurable (f := X i) (by simp only [hX]; fun_prop)
    rw [(hev i).map_eq] at this
    exact this.symm
  have var : Var[fun y => ‖d + L y‖ ^ 2; normal α] = ∑ i, (4 * ⟪d, L (b i)⟫_ℝ ^ 2 + 2 * (‖L (b i)‖ ^ 2) ^ 2) := by
    rw [← hφ.variance_fun_comp hm.aemeasurable]
    simp only [hsum]
    rw [variance_const_add S2.aestronglyMeasurable, ← sum_congr rfl fun i _ => (ax i).2.2, ← variance_sum_pi fun i => (ax i).1]
    congr 1; ext x; simp [hX]
  refine ⟨all, mean, ?_⟩
  have v := variance_eq_sub all
  simp only [Pi.pow_apply] at v
  rw [var, mean, sum_add_distrib, ← mul_sum, ← mul_sum] at v
  have a1 : ∑ i, (‖L (b i)‖ ^ 2) ^ 2 ≤ l * frob L := by
    rw [← hs, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa [b.orthonormal.1 i] using hl (b i)) (sq_nonneg _)
  have a2 : ∑ i, ⟪d, L (b i)⟫_ℝ ^ 2 ≤ l * ‖d‖ ^ 2 := by
    simp only [← ContinuousLinearMap.adjoint_inner_left, b.sum_sq_inner_left]
    exact adjoint_le hl0 hl d
  linarith

theorem chernoff_holds : Chernoff := by
  intro α γ _ _ L c θ hc hθ hl
  rcases (Laplace.frob_nonneg L).eq_or_lt with h0 | h0
  · have : {y | θ * frob L < ‖L y‖ ^ 2} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
      have := hl y
      simp only [Set.mem_ofPred_eq, ← h0, mul_zero, zero_mul] at hy this
      linarith
    simp [this]
  obtain ⟨e, he, hs, -, h⟩ := Laplace.exists_weights L hl
  have hθ0 : 0 < θ := by linarith
  have hl0 : 0 < c * frob L := by positivity
  set t := (1 - 1 / θ) / (2 * (c * frob L)) with ht
  have t0 : 0 < t := div_pos (by rw [sub_pos, div_lt_one hθ0]; exact hθ) (by positivity)
  have key : ∀ i, (1 / θ) ^ (e i / (c * frob L)) ≤ 1 + 2 * (-t * e i) := fun i => by
    have := rpow_one_add_le_one_add_mul_self (s := 1 / θ - 1) (by linarith [one_div_pos.2 hθ0])
      (div_nonneg (he i).1 hl0.le) ((div_le_one hl0).2 (he i).2)
    rw [add_sub_cancel] at this
    refine this.trans_eq ?_
    rw [ht]; field_simp; ring
  have kp : ∀ i, 0 < (1 / θ) ^ (e i / (c * frob L)) := fun i => by positivity
  obtain ⟨hi, e1⟩ := h (-t) fun i => (kp i).trans_le (key i)
  simp only [neg_mul, neg_neg] at hi e1
  have m := measure_ge_le_exp_mul_mgf (μ := normal α) (X := fun y => ‖L y‖ ^ 2) (θ * frob L) t0.le hi
  refine (measure_mono (t := {y | θ * frob L ≤ ‖L y‖ ^ 2}) fun y (hy : θ * frob L < ‖L y‖ ^ 2) => hy.le).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 (le_trans m ?_))
  have b : mgf (fun y => ‖L y‖ ^ 2) (normal α) t ≤ exp (log θ / (2 * c)) := by
    refine e1.trans_le ((prod_le_prod₀ (fun i _ => rpow_nonneg (by simpa using ((kp i).trans_le (key i)).le) _) fun i _ =>
      rpow_le_rpow_of_nonpos (kp i) (by simpa using key i) (by norm_num)).trans_eq ?_)
    simp only [← rpow_mul (one_div_pos.2 hθ0).le]
    rw [← rpow_sum_of_pos (one_div_pos.2 hθ0), ← sum_mul, ← sum_div, hs, rpow_def_of_pos (one_div_pos.2 hθ0), one_div, log_inv]
    congr 1; field_simp
  refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ht]
  congr 1; field_simp; ring

end LowerBounds.Reject.Rests
