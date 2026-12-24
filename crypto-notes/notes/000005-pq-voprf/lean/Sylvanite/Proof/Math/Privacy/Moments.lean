import Sylvanite.Proof.Math.Privacy.Defs

/-!
# Even moments of Gaussian vectors
-/

namespace Sylvanite.Privacy

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

/-- The 2k-th moment of a standard Gaussian: 1 · 3 · … · (2k - 1). -/
noncomputable def gm (k : ℕ) : ℝ := ∏ i ∈ range k, (1 + 2 * (i : ℝ))

theorem gm_pos (k : ℕ) : 0 < gm k := prod_pos fun i _ => by positivity

theorem gm_succ (k : ℕ) : gm (k + 1) = gm k * (1 + 2 * k) := prod_range_succ _ _

private theorem integrable_pow_exp (n : ℕ) :
    Integrable fun x : ℝ => x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := n)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  simpa only [Real.rpow_natCast] using h

private theorem integral_pow_exp_succ (n : ℕ) :
    ∫ x : ℝ, x ^ (n + 2) * Real.exp (-(1 / 2) * x ^ 2)
      = (n + 1) * ∫ x : ℝ, x ^ n * Real.exp (-(1 / 2) * x ^ 2) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (n + 1)) (u' := fun x => ((n : ℝ) + 1) * x ^ n)
    (v := fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2))
    (v' := fun x => -x * Real.exp (-(1 / 2) * x ^ 2))
    (fun x _ => by simpa using hasDerivAt_pow (n + 1) x)
    (fun x _ => by
      have := ((hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)).exp
      refine this.congr_deriv ?_
      push_cast; ring)
    ((integrable_pow_exp (n + 2)).neg.congr (ae_of_all _ fun x => by simp; ring))
    (((integrable_pow_exp n).const_mul ((n : ℝ) + 1)).congr (ae_of_all _ fun x => by simp; ring))
    (integrable_pow_exp (n + 1))
  rw [← integral_const_mul, ← neg_inj, ← integral_neg]
  simp only [mul_assoc] at h
  rw [← h]
  congr 1; ext x; ring

theorem integral_gaussianReal_pow (k : ℕ) : ∫ x, x ^ (2 * k) ∂gaussianReal 0 1 = gm k := by
  have key : ∀ n : ℕ, ∫ x, x ^ n ∂gaussianReal 0 1
      = (√(2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ n * Real.exp (-(1 / 2) * x ^ 2) := fun n => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    congr 1; ext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]; ring
  induction k with
  | zero => simp [gm]
  | succ k ih =>
    rw [gm_succ, ← ih, key, key, show 2 * (k + 1) = 2 * k + 2 by ring, integral_pow_exp_succ]
    push_cast; ring

theorem lintegral_gaussianReal_pow (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂gaussianReal 0 1 = ENNReal.ofReal (gm k) := by
  rw [← integral_gaussianReal_pow, ofReal_integral_eq_lintegral_ofReal]
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0∞)
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [pow_mul]
  · exact ae_of_all _ fun x => by simp only [pow_mul]; positivity

theorem lintegral_inner_pow {ι : Type*} [Fintype ι] (b : ι → ℝ) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((∑ i, b i * x i) ^ (2 * k)) ∂stdGaussian (EuclideanSpace ℝ ι)
      = ENNReal.ofReal (gm k * (∑ i, b i ^ 2) ^ k) := by
  set B : EuclideanSpace ℝ ι := WithLp.toLp 2 b with hB
  set L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ B with hL
  have hLx : ∀ x : EuclideanSpace ℝ ι, ∑ i, b i * x i = L x := fun x => by
    simp [hL, hB, PiLp.inner_apply, mul_comm]
  have hn : ‖B‖ ^ 2 = ∑ i, b i ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, hB]
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map L = (gaussianReal 0 1).map (‖B‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul, variance_dual_stdGaussian,
      integral_strongDual_stdGaussian]
    congr 1
    · simp
    · ext; simp [hL]
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (y ^ (2 * k)) := by fun_prop
  simp_rw [hLx]
  rw [← lintegral_map hm L.continuous.measurable, hmap, lintegral_map hm (by fun_prop)]
  simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg B) _)]
  rw [lintegral_const_mul _ hm, lintegral_gaussianReal_pow,
    ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg B) _), pow_mul, hn, mul_comm]

/-- The rising product x (x + 2s) (x + 4s) ⋯ with k factors. -/
private noncomputable def rp (s x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (x + 2 * i * s)

private theorem rp_add (s x y : ℝ) (k : ℕ) :
    rp s (x + y) k = ∑ p ∈ antidiagonal k, (k.choose p.1 : ℝ) * (rp s x p.1 * rp s y p.2) := by
  induction k with
  | zero => simp [rp]
  | succ k ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => rp s x i * rp s y j), rp,
      prod_range_succ, ← rp, ih, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have h := mem_antidiagonal.1 hp
    rw [← Nat.choose_symm_of_eq_add h.symm]
    simp only [rp, prod_range_succ]
    rw [← h]; push_cast; ring

private theorem rp_nonneg {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ rp s x k :=
  prod_nonneg fun i _ => by positivity

private theorem pow_mul_gm_le {s l : ℝ} (h0 : 0 ≤ l) (h : l ≤ s) (k : ℕ) :
    l ^ k * gm k ≤ rp s l k := by
  rw [gm, rp, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

private theorem lintegral_weighted {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (l : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ l i) (h : ∀ i, l i ≤ s) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((∑ i, l i * x i ^ 2) ^ k) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      ≤ ENNReal.ofReal (rp s (∑ i, l i) k) := by
  induction n generalizing k with
  | zero =>
    simp only [univ_eq_empty, sum_empty, lintegral_const, measure_univ, mul_one]
    cases k with
    | zero => simp [rp]
    | succ k => simp
  | succ n ih =>
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
    rw [← hp.lintegral_comp (by fun_prop)]
    have hS : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, l i.succ * y i ^ 2 := fun y =>
      sum_nonneg fun i _ => mul_nonneg (h0 _) (sq_nonneg _)
    have hexp : ∀ z : ℝ × (Fin n → ℝ), ENNReal.ofReal ((∑ i, l i *
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm z) i ^ 2) ^ k)
        = ∑ p ∈ antidiagonal k, ENNReal.ofReal (k.choose p.1 * l 0 ^ p.1) *
          (ENNReal.ofReal (z.1 ^ (2 * p.1)) *
            ENNReal.ofReal ((∑ i, l i.succ * z.2 i ^ 2) ^ p.2)) := fun z => by
      have h00 := h0 0
      have hz := hS z.2
      have e : (∑ i, l i * ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm z) i ^ 2)
          = l 0 * z.1 ^ 2 + ∑ i, l i.succ * z.2 i ^ 2 := by
        simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [e, (Commute.all _ _).add_pow', ENNReal.ofReal_sum_of_nonneg
        (fun p _ => by simp only [nsmul_eq_mul]; positivity)]
      refine sum_congr rfl fun p _ => ?_
      rw [← ENNReal.ofReal_mul (by rw [pow_mul]; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [nsmul_eq_mul, mul_pow, pow_mul]; ring
    simp_rw [hexp]
    rw [lintegral_finsetSum _ (fun p _ => by fun_prop), Fin.sum_univ_succ, rp_add,
      ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (by positivity)
        (mul_nonneg (rp_nonneg hs (h0 0) _) (rp_nonneg hs (sum_nonneg fun i _ => h0 _) _)))]
    refine sum_le_sum fun p _ => ?_
    have h00 := h0 0
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (x ^ (2 * p.1)))
        (g := fun y : Fin n → ℝ => ENNReal.ofReal ((∑ i, l i.succ * y i ^ 2) ^ p.2))
        (by fun_prop) (Measurable.aemeasurable (by fun_prop)), lintegral_gaussianReal_pow, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (by positivity) (rp_nonneg hs h00 _))]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ih _ (fun i => h0 _) (fun i => h _) _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_mul_gm_le h00 (h 0) _) (by positivity)

/-- Moments of ‖M x‖² for a standard Gaussian x, from bounds s2 on the squared operator norm
and F2 on the squared Frobenius norm of M. -/
theorem lintegral_mulVec_pow_le {I ι : Type*} [Fintype I] [Fintype ι] (M : Matrix I ι ℝ)
    {s2 F2 : ℝ} (hs : 0 ≤ s2) (hop : ∀ x : ι → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ s2 * ∑ j, x j ^ 2)
    (hF : ∑ i, ∑ j, M i j ^ 2 ≤ F2) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((∑ i, (M *ᵥ x) i ^ 2) ^ k) ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ ENNReal.ofReal (∏ i ∈ range k, (F2 + 2 * i * s2)) := by
  classical
  have hH : (Mᵀ * M).IsHermitian := by simpa using isHermitian_conjTranspose_mul_self M
  set e := Fintype.equivFin ι
  set b := hH.eigenvectorBasis.reindex e with hb
  set l : Fin (Fintype.card ι) → ℝ := fun i => hH.eigenvalues (e.symm i) with hl
  have hq : ∀ x y : ι → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * M) *ᵥ y) := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have hsq : ∀ x : ι → ℝ, ∑ i, (M *ᵥ x) i ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := fun x => by
    simp [dotProduct, sq]
  have hbb : ∀ i j, (b i : ι → ℝ) ⬝ᵥ (b j : ι → ℝ) = if i = j then 1 else 0 := fun i j => by
    rw [← orthonormal_iff_ite.1 b.orthonormal i j, PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have hev : ∀ i, (Mᵀ * M) *ᵥ (b i : ι → ℝ) = l i • (b i : ι → ℝ) := fun i => by
    simpa [hb, hl] using hH.mulVec_eigenvectorBasis (e.symm i)
  have hMb : ∀ i j, (M *ᵥ (b i : ι → ℝ)) ⬝ᵥ (M *ᵥ (b j : ι → ℝ)) = if i = j then l i else 0 :=
    fun i j => by
      rw [hq, hev, dotProduct_smul, hbb]; split_ifs with h <;> simp [h]
  have hl1 : ∀ i, l i = ∑ r, (M *ᵥ (b i : ι → ℝ)) r ^ 2 := fun i => by rw [hsq, hMb]; simp
  have h0 : ∀ i, 0 ≤ l i := fun i => by rw [hl1]; positivity
  have hle : ∀ i, l i ≤ s2 := fun i => by
    have h1 := hbb i i
    simp only [if_true, dotProduct, ← sq] at h1
    have := hop (b i)
    rwa [h1, mul_one, ← hl1] at this
  have htr : ∑ i, l i ≤ F2 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h1
    rw [hl, e.symm.sum_comp hH.eigenvalues, ← h1]
    refine le_of_eq_of_le ?_ hF
    rw [sum_comm]
    simp [trace, mul_apply, sq]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map (by fun_prop) (by fun_prop)]
  have hx : ∀ x : Fin (Fintype.card ι) → ℝ,
      ∑ r, (M *ᵥ (∑ i, x i • b i : EuclideanSpace ℝ ι)) r ^ 2 = ∑ i, l i * x i ^ 2 := fun x => by
    rw [hsq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul, sum_dotProduct,
      dotProduct_sum, smul_dotProduct, dotProduct_smul, hMb, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    simp; ring
  simp_rw [hx]
  refine (lintegral_weighted hs _ l h0 hle k).trans (ENNReal.ofReal_le_ofReal ?_)
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => by linarith
  have : 0 ≤ ∑ i, l i := sum_nonneg fun i _ => h0 i
  positivity

/-- Moments of ‖x‖² for a standard Gaussian x. -/
theorem lintegral_sq_pow_le {ι : Type*} [Fintype ι] (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((∑ j, x j ^ 2) ^ k) ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ ENNReal.ofReal (∏ i ∈ range k, ((Fintype.card ι : ℝ) + 2 * i)) := by
  classical
  have h := lintegral_mulVec_pow_le (1 : Matrix ι ι ℝ) (s2 := 1) (F2 := Fintype.card ι)
    zero_le_one (fun x => by simp) (by simp [one_apply]) k
  simpa using h

end Sylvanite.Privacy
