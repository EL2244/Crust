import Common.HintMlwe.Proof.Covariance
import Common.Tools.GaussVec
/-! # The hints for one secret, real and simulated -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal MatrixOrder

set_option linter.unusedSectionVars false

namespace Common.Gauss.HintBlock

variable {n M : ℕ}

abbrev Idx (M n : ℕ) := Fin M × Fin (n * 256)

/-- The mean of `G` over hints drawn at width 2 around `u`. -/
def hintMean (u : E (Idx M n)) (G : (Fin M → Vec n ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (each M fun i => each _ fun k => gauss 2 (u (i, k))) G

lemma hintMean_eq (u : E (Idx M n)) (G : (Fin M → Vec n ℤ) → ℝ≥0∞) :
    hintMean u G = ∫⁻ z, G (fun i k => z (i, k)) ∂(RR 2 u) := by
  rw [hintMean, mean_each2_gauss two_ne_zero, RR_apply]

lemma measurable_hintMean (G : (Fin M → Vec n ℤ) → ℝ≥0∞) : Measurable fun u : E (Idx M n) => hintMean u G := by
  simp_rw [hintMean_eq]
  exact Measurable.lintegral_kernel (κ := RR 2) (measurable_of_countable _)

/-- The value of the map at `s` and `h`. -/
def Φ (o : Fin M → Out) (g : Vec n ℤ → (Fin M → Vec n ℤ) → ℝ≥0∞) (S : Matrix (Idx M n) (Idx M n) ℝ)
    (s : Vec n ℤ) (h : Fin (n * 256) → ℝ) : ℝ≥0∞ :=
  ∫⁻ u, hintMean u (g s) ∂N (WithLp.toLp 2 (stack n o *ᵥ h)) S

lemma measurable_Φ (o : Fin M → Out) (g : Vec n ℤ → (Fin M → Vec n ℤ) → ℝ≥0∞) (S : Matrix (Idx M n) (Idx M n) ℝ) :
    Measurable fun p : Vec n ℤ × (Fin (n * 256) → ℝ) => Φ o g S p.1 p.2 := by
  refine measurable_from_prod_countable_right fun s => ?_
  have e : (fun h : Fin (n * 256) → ℝ => Φ o g S s h) = fun h => ∫⁻ x, hintMean
      (WithLp.toLp 2 (stack n o *ᵥ h) + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) (g s) ∂stdGaussian (E (Idx M n)) :=
    funext fun h => lintegral_N _ _ (measurable_hintMean (g s))
  change Measurable (fun h : Fin (n * 256) → ℝ => Φ o g S s h)
  rw [e]
  refine Measurable.lintegral_prod_right' (f := fun p : (Fin (n * 256) → ℝ) × E (Idx M n) => hintMean
      (WithLp.toLp 2 (stack n o *ᵥ p.1) + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) p.2) (g s))
    ((measurable_hintMean (g s)).comp ?_)
  refine Continuous.measurable ?_
  refine Continuous.add ?_ ((ContinuousLinearMap.continuous _).comp continuous_snd)
  exact (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const continuous_fst)

lemma scale_cast (c : Fin 256 → ℤ) (s : Vec n ℤ) (k : Fin (n * 256)) :
    scale c (fun k => (s k : ℝ)) k = ((scale c s k : ℤ) : ℝ) := by
  simp only [scale, ringMul]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- Hints at width `σ` around `C s`, against the mixed draw of the map. -/
theorem inner_within {σ B sg : ℝ} (hσ : 2 < σ) (hB : 0 < B) (hsg : sg ^ 2 = (σ ^ 2 - 4) / B) (o : Fin M → Out)
    (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef) (g : Vec n ℤ → (Fin M → Vec n ℤ) → ℝ≥0∞) (s : Vec n ℤ) :
    let K := ENNReal.ofReal (Real.exp (logBand 2 (Fintype.card (Idx M n))))
    let S := (σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ))
    let inn := mean (each M fun i => each _ fun k => gauss σ ((scale (sampleInBall (o i)) s k : ℤ) : ℝ)) (g s)
    let mid := ∫⁻ y, Φ o g S s ((fun k => (s k : ℝ)) + y) ∂Gd 0 (fun _ : Fin (n * 256) => sg)
    inn ≤ K * mid ∧ mid ≤ K * inn := by
  intro K S inn mid
  have hσ0 : σ ≠ 0 := by linarith
  have h0 : 0 ≤ σ ^ 2 - 4 := by nlinarith
  set μ : E (Idx M n) := WithLp.toLp 2 (stack n o *ᵥ fun k => (s k : ℝ))
  have hμ : ∀ p : Idx M n, μ p = ((scale (sampleInBall (o p.1)) s p.2 : ℤ) : ℝ) := by
    intro p
    change (stack n o *ᵥ fun k => (s k : ℝ)) p = _
    rw [stack_mulVec, scale_cast]
  have hinn : inn = ∫⁻ z, g s (fun i k => z (i, k)) ∂Dz (fun _ => σ) μ := by
    change mean _ _ = _
    rw [mean_each2_gauss hσ0 (fun p => ((scale (sampleInBall (o p.1)) s p.2 : ℤ) : ℝ))]
    congr 1
    change _ = D (fun _ => σ) μ.ofLp
    congr 1
    funext p
    exact (hμ p).symm
  have hdiag : (diagonal fun _ : Idx M n => σ ^ 2 - 2 ^ 2) = diagonal fun _ => σ ^ 2 - 4 := by norm_num
  have hbind : ∫⁻ z, g s (fun i k => z (i, k)) ∂((N μ (diagonal fun _ => σ ^ 2 - 4)).bind (RR 2)) =
      ∫⁻ u, hintMean u (g s) ∂N μ (diagonal fun _ => σ ^ 2 - 4) := by
    rw [Measure.lintegral_bind (RR 2).measurable.aemeasurable (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [hintMean_eq]
  have hmix : mid = ∫⁻ u, hintMean u (g s) ∂N μ (diagonal fun _ => σ ^ 2 - 4) :=
    mix (stack n o) (fun k => (s k : ℝ)) hsg (cov_psd hB h0 o hP) h0 (measurable_hintMean (g s))
  have hs := discrete_near_rounded (ι := Idx M n) (α := 2) (sg := fun _ => σ) (by norm_num) (fun _ => hσ.le) μ
  simp only [hdiag] at hs
  constructor
  · rw [hinn, hmix, ← hbind]
    exact (lintegral_mono' hs.1 le_rfl).trans_eq (by rw [lintegral_smul_measure]; rfl)
  · rw [hinn, hmix, ← hbind]
    exact (lintegral_mono' hs.2 le_rfl).trans_eq (by rw [lintegral_smul_measure]; rfl)

end Common.Gauss.HintBlock
