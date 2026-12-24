import Ml87.ShortLived.Proof.Copied
import Ml87.Common.HintMlwe.Proof.Inner
import Ml87.Common.Tools.GaussFraction
-- A copy of `ShortLived.Proof.Hints` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The hints of one part of the share, real and from the copy

When the covariance of `hintMeasure` is positive semidefinite, a copy around `s` gives a continuous Gaussian around `C s`
with covariance `ω I`, and its rounding at width 2 lies within a ratio of the discrete Gaussian around `C s`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal MatrixOrder
namespace ShortLived.Hints
open Common Common.Gauss
variable {m n : ℕ}

/-- The covariance of the hints on `m` ring elements is positive semidefinite. It is when `CᵀC ≤ B`. -/
abbrev Fills (m : ℕ) (ω B : ℝ) (cs : Fin n → Fin 256 → ℤ) : Prop :=
  (ω • (1 - B⁻¹ • (stack m cs * (stack m cs)ᵀ))).PosSemidef

theorem stack_mulVec (cs : Fin n → Fin 256 → ℤ) (y : Vec m ℝ) (i : Fin n × Fin (m * 256)) :
    (stack m cs *ᵥ y) i = scale (cs i.1) y i.2 := by
  simp only [stack, mulVec, dotProduct, of_apply]
  exact scale_single _ y i.2

/-- The mass of the real hints `c_k s + y_k` at `z`, for nonces of width `y`. -/
def real (y : ℝ) (cs : Fin n → Fin 256 → ℤ) (s : Vec m ℤ) (z : Fin n × Fin (m * 256) → ℤ) : ℝ≥0∞ :=
  ∏ k, ∏ i, gauss y 0 (z (k, i) - scale (cs k) s i)
/-- The mass at `z` of the hints drawn from a copy around `s`. -/
def fromCopy (y B : ℝ) (cs : Fin n → Fin 256 → ℤ) (s : Vec m ℤ) (z : Fin n × Fin (m * 256) → ℤ) : ℝ≥0∞ :=
  ∫⁻ e, hintMeasure m (Widths.cont y) B cs ((fun i => (s i : ℝ)) + e) {z} ∂normal m (Widths.copy B y)
/-- The ratio of the rounding at width 2 on `n` hints of `m` ring elements. -/
def band (n m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (rexp (logBand 2 (Fintype.card (Fin n × Fin (m * 256)))))

lemma measurable_rr (z : Fin n × Fin (m * 256) → ℤ) : Measurable fun u : E (Fin n × Fin (m * 256)) => RR 2 u {z} :=
  (RR 2).measurable_coe (measurableSet_singleton z)

/-- The real hints and those from the copy are within the band of each other, at each share and each value. -/
theorem near {y B : ℝ} (hy : 2 < y) (hB : 0 < B) {cs : Fin n → Fin 256 → ℤ} (hP : Fills m (Widths.cont y) B cs)
    (s : Vec m ℤ) (z : Fin n × Fin (m * 256) → ℤ) :
    real y cs s z ≤ band n m * fromCopy y B cs s z ∧ fromCopy y B cs s z ≤ band n m * real y cs s z := by
  have hy0 : y ≠ 0 := by linarith
  have h0 : 0 ≤ Widths.cont y := by unfold Widths.cont; nlinarith
  have hsg : Widths.copy B y ^ 2 = Widths.cont y / B := Real.sq_sqrt (by positivity)
  set μ : E (Fin n × Fin (m * 256)) := WithLp.toLp 2 (stack m cs *ᵥ fun k => (s k : ℝ))
  have hμ : ∀ p : Fin n × Fin (m * 256), μ.ofLp p = ((scale (cs p.1) s p.2 : ℤ) : ℝ) := by
    intro p
    change (stack m cs *ᵥ fun k => (s k : ℝ)) p = _
    rw [stack_mulVec, HintBlock.scale_cast]
  have hreal : real y cs s z = Dz (fun _ => y) μ {z} := by
    rw [Dz_apply, D_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
    rw [hμ, ← ofReal_dpm hy0, ← dpm_add_int, zero_add]
  have hcopy : fromCopy y B cs s z = (RR 2 ∘ₘ N μ (diagonal fun _ => y ^ 2 - 2 ^ 2)) {z} := by
    have hd : (diagonal fun _ : Fin n × Fin (m * 256) => y ^ 2 - 2 ^ 2) = diagonal fun _ => Widths.cont y := by
      unfold Widths.cont; norm_num
    rw [hd, Measure.bind_apply (measurableSet_singleton z) (RR 2).measurable.aemeasurable, fromCopy, normal_eq_Gd]
    simp only [hintMeasure_apply]
    exact mix (stack m cs) (fun k => (s k : ℝ)) hsg hP h0 (measurable_rr z)
  have hs := discrete_near_rounded (ι := Fin n × Fin (m * 256)) (α := 2) (sg := fun _ => y) (by norm_num)
    (fun _ => hy.le) μ
  rw [hreal, hcopy]
  exact ⟨hs.1 {z}, hs.2 {z}⟩

/-- The two bands stay under the factor of the plan. -/
theorem band_le (n : ℕ) : band n 7 * band n 8 ≤ ENNReal.ofReal (rexp (2 * (n + 1) * 3840 / 2 ^ 100)) := by
  unfold band
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h1 := logBand_two_le
  have h2 : (2 : ℝ) ^ (-(100.4 : ℝ)) ≤ 2 ^ (-(100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-(100 : ℝ)) = 1 / 2 ^ 100 := by
    rw [Real.rpow_neg (by norm_num), one_div]
    norm_cast
  unfold logBand at h1 ⊢
  set L := Real.log ((1 + delta 2) / (1 - delta 2))
  have hL : (3840 : ℝ) * L ≤ 2 / 2 ^ 100 := by push_cast at h1; linarith
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * 1792 * L + n * 2048 * L = n * (3840 * L) := by ring
    _ ≤ n * (2 / 2 ^ 100) := by gcongr
    _ ≤ 2 * (n + 1) * 3840 / 2 ^ 100 := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ShortLived.Hints
