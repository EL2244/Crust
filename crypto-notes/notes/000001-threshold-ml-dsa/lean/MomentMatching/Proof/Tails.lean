import MomentMatching.Proof.Coupling
import MomentMatching.Proof.SecondMoment
/-! # Half-space tails on the coset -/

section
set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix Complex
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem two_γ1_Ioi : 2 * γ1 (Set.Ioi 0) = 1 := by
  have hsym : γ1 (Set.Iio 0) = γ1 (Set.Ioi 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    simp only [neg_zero] at h
    have e : γ1 (Set.Ioi 0) = (γ1.map fun x => -x) (Set.Ioi 0) := by rw [h]
    rw [e, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext x; simp
  have h0 : γ1 {0} = 0 := by
    have : NullSingletonClass γ1 := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have hu : γ1 (Set.Iio 0) + γ1 (Set.Ici 0) = 1 := by
    rw [← measure_union (Set.disjoint_left.2 fun x hx hx' => by simp at hx hx'; linarith) measurableSet_Ici,
      Set.Iio_union_Ici, measure_univ]
  have hc : γ1 (Set.Ici 0) = γ1 (Set.Ioi 0) := by
    refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
    calc γ1 (Set.Ici 0) ≤ γ1 ({0} ∪ Set.Ioi 0) := measure_mono fun x hx => by
          rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with h | h
          · left; exact h.symm
          · right; exact h
      _ ≤ γ1 {0} + γ1 (Set.Ioi 0) := measure_union_le _ _
      _ = γ1 (Set.Ioi 0) := by rw [h0, zero_add]
  rw [hsym, hc] at hu
  rw [two_mul]; exact hu

theorem one_le_two_gauss {m y t : ℝ} (ht : 0 < t) (hy : y < m) :
    1 ≤ 2 * gaussianReal m (Gauss.sq0 t) (Set.Ioi y) := by
  rw [← map_affine_γ1' t m, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  calc (1 : ℝ≥0∞) = 2 * γ1 (Set.Ioi 0) := two_γ1_Ioi.symm
    _ ≤ _ := by
        gcongr
        intro ξ hξ
        simp only [Set.mem_Ioi, Set.mem_preimage] at hξ ⊢
        have : 0 < t * ξ := mul_pos ht hξ
        linarith

theorem gauss_Ioi_eq {m y t : ℝ} (ht : 0 < t) :
    gaussianReal m (Gauss.sq0 t) (Set.Ioi y) =
      ∫⁻ s, (Set.Ioi y).indicator (fun _ => (1 : ℝ≥0∞)) s * ENNReal.ofReal (Gauss.phi1 t (s - m)) := by
  have hv : Gauss.sq0 t ≠ 0 := Gauss.sq0_ne ht
  rw [gaussianReal_apply m hv, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Ioi y
  · simp only [Set.indicator_of_mem hs, one_mul, gaussianPDF]
    rw [Gauss.gaussianPDFReal_eq_phi1 ht]
  · simp [Set.indicator_of_notMem hs]

theorem dist_bt (b : ι → ℝ) {t : ℝ} (hbt : ∑ k, b k ^ 2 + t ^ 2 = 1) :
    ((Hermite.γ ι).prod γ1).map (fun q => ∑ k, b k * q.1 k + t * q.2) = γ1 := by
  have hm : Measurable fun q : (ι → ℝ) × ℝ => ∑ k, b k * q.1 k + t * q.2 := by fun_prop
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := (Hermite.γ ι).prod γ1) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ℓ => ?_)
  rw [charFun_apply_real, charFun_apply_real, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have e : ∀ q : (ι → ℝ) × ℝ, exp ((ℓ : ℂ) * ((∑ k, b k * q.1 k + t * q.2 : ℝ) : ℂ) * I) =
      exp ((∑ k, (ℓ * b k) * q.1 k : ℝ) * I) * exp (((ℓ * t : ℝ) : ℂ) * (q.2 : ℂ) * I) := by
    intro q
    have h : (ℓ * (∑ k, b k * q.1 k + t * q.2) : ℝ) = (∑ k, (ℓ * b k) * q.1 k) + (ℓ * t) * q.2 := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · ring
    rw [← Complex.exp_add]; congr 1
    calc (ℓ : ℂ) * ((∑ k, b k * q.1 k + t * q.2 : ℝ) : ℂ) * I
        = ((ℓ * (∑ k, b k * q.1 k + t * q.2) : ℝ) : ℂ) * I := by push_cast; ring
      _ = _ := by rw [h]; push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (f := fun y : ι → ℝ => exp ((∑ k, (ℓ * b k) * y k : ℝ) * I))
    (g := fun x : ℝ => exp (((ℓ * t : ℝ) : ℂ) * (x : ℂ) * I)), cfG, cf1, cf1, ← Complex.exp_add]
  congr 1
  have h1 : ∑ k, (ℓ * b k) ^ 2 = ℓ ^ 2 * (1 - t ^ 2) := by
    rw [show (1 - t ^ 2) = ∑ k, b k ^ 2 by linarith, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hr : -(∑ k, (ℓ * b k) ^ 2) / 2 + -(ℓ * t) ^ 2 / 2 = -ℓ ^ 2 / 2 := by rw [h1]; ring
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  push_cast at hc ⊢
  linear_combination hc

theorem lint_gauss_bt (b : ι → ℝ) {t : ℝ} (ht : 0 < t) (hbt : ∑ k, b k ^ 2 + t ^ 2 = 1) {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∫⁻ Y, gaussianReal (∑ k, b k * Y k) (Gauss.sq0 t) S ∂Hermite.γ ι = γ1 S := by
  have hm : Measurable fun q : (ι → ℝ) × ℝ => ∑ k, b k * q.1 k + t * q.2 := by fun_prop
  conv_rhs => rw [← dist_bt b hbt, Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  refine lintegral_congr fun Y => ?_
  rw [← map_affine_γ1' t, Measure.map_apply (by fun_prop) hS]
  congr 1
  ext ξ; simp only [Set.mem_preimage]; ring_nf

end
end MomentMatching.Proof
end

section
set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ashape_empty (σ : ι → ℝ) (hh : ℝ) (co Z : ι → ℝ) :
    ashape (uQ σ hh (fun i : Empty => i.elim) (fun i : Empty => i.elim))
      (βQ σ hh co (fun i : Empty => i.elim) (fun i : Empty => i.elim) (fun i : Empty => i.elim)) Z =
      rhoY σ hh co Z := by
  rw [ashapeQ σ hh co _ _ _ (fun i => i.elim) Z]
  simp [rhoY]

theorem cosetRho {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {hh ϖ ε : ℝ}
    (co : ι → ℝ) (W : G) (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (hh1 : 1 ≤ hh) (hϖ : 0 < ϖ)
    (hϖ1 : ϖ < 1) (hε : 0 ≤ ε) (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε) :
    ENNReal.ofReal ((1 - ε) / Fintype.card G) * ENNReal.ofReal (I0 σ hh) ≤
        (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) else 0) ≤
        ENNReal.ofReal ((1 + ε) / Fintype.card G) * ENNReal.ofReal (I0 σ hh) := by
  have hh0 : 0 < hh := by linarith
  have hb : 1 + ∑ i : Empty, (∑ j, (fun i : Empty => (i.elim : ι → ℝ)) i j ^ 2) /
      (fun i : Empty => (i.elim : ℝ)) i ^ 2 ≤ 2 * hh / ϖ ^ 2 := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hc := cosetQ (K := Empty) (T := Unit) (μ := Measure.dirac ()) co (fun i => i.elim) (fun i => i.elim) W hA
    hσ hh0 hϖ hε hg (fun i => i.elim) hb (fun _ => 1) (fun _ => fun i => i.elim) measurable_const measurable_const
  simp only [one_mul, lintegral_dirac, ashape_empty] at hc
  have hI : ∫⁻ Z, ENNReal.ofReal (rhoY σ hh co Z) = ENNReal.ofReal (I0 σ hh) := by
    have := lint_Y hσ hh0 co (H := fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at this
    exact this
  rw [hI] at hc
  exact hc

end

theorem tail_holds : Tail := by
  intro ι G _ _ _ _ Ab σ ϖ ε hh co W b y hA hσ hϖ hϖ1 hε0 hε1 hh1 hg hb
  have hh0 : 0 < hh := by linarith
  have hε : ε < 1 := by linarith
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hG' : (0 : ℝ) < Fintype.card G := by exact_mod_cast hG
  set B2 := ∑ k, b k ^ 2 with hB2
  have hB0 : 0 ≤ B2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  set t := √(1 - B2) with htd
  have hϖ2 : 0 < ϖ ^ 2 := by positivity
  have ht2 : t ^ 2 = 1 - B2 := Real.sq_sqrt (by nlinarith)
  have ht : 0 < t := Real.sqrt_pos.2 (by nlinarith)
  have hbt : ∑ k, b k ^ 2 + t ^ 2 = 1 := by rw [ht2]; ring
  set A := ENNReal.ofReal ((1 - ε) / Fintype.card G) with hAd
  set Bc := ENNReal.ofReal ((1 + ε) / Fintype.card G) with hBd
  set I := ENNReal.ofReal (I0 σ hh) with hId
  have hA0 : A ≠ 0 := by rw [hAd]; exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG')).ne'
  have hI0 : I ≠ 0 := by rw [hId]; exact (ENNReal.ofReal_pos.2 (I0_pos hσ hh0)).ne'
  have hIt : I ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr := e1_ratio hG hε hε0
  have h1 := cosetRho co W hA hσ hh1 hϖ hϖ1 hε0 hg
  set C := (t * √(2 * Real.pi))⁻¹ with hCd
  have hC : 0 ≤ C := by have := Real.pi_pos; positivity
  set c : ℝ → ℝ≥0∞ := fun s => (Set.Ioi y).indicator (fun _ => ENNReal.ofReal C) s with hcd
  have hcm : Measurable c := measurable_const.indicator measurableSet_Ioi
  have hbnd : 1 + ∑ i : Unit, (∑ j, (fun _ : Unit => b) i j ^ 2) / (fun _ : Unit => t) i ^ 2 ≤ 2 * hh / ϖ ^ 2 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [ht2, ← hB2]
    have hne : 1 - B2 ≠ 0 := by nlinarith
    have h1' : 1 + B2 / (1 - B2) = 1 / (1 - B2) := by field_simp; ring
    rw [h1', div_le_div_iff₀ (by nlinarith) hϖ2]
    nlinarith
  have hc := (cosetQ (K := Unit) (T := ℝ) (μ := volume) co (fun _ => b) (fun _ => t) W hA hσ hh0 hϖ hε0 hg
    (fun _ => ht) hbnd c (fun s => fun _ => s) hcm (by fun_prop)).2
  have hpt : ∀ Z : ι → ℝ, ∫⁻ s, c s * ENNReal.ofReal (ashape (uQ σ hh (fun _ : Unit => b) (fun _ => t))
      (βQ σ hh co (fun _ : Unit => b) (fun _ => t) (fun _ => s)) Z) =
      ENNReal.ofReal (rhoY σ hh co Z) * gaussianReal (∑ k, b k * YR σ hh co Z k) (Gauss.sq0 t) (Set.Ioi y) := by
    intro Z
    rw [gauss_Ioi_eq ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    have hsh := rho_phi_shape σ hh co (fun _ : Unit => b) (t := fun _ => t) (fun _ => ht) (fun _ => s) Z
    have hphi : Gauss.phi (fun _ : Unit => t) (fun i => (fun _ : Unit => s) i - ∑ j, (fun _ : Unit => b) i j * YR σ hh co Z j) =
        Gauss.phi1 t (s - ∑ k, b k * YR σ hh co Z k) := by
      simp [Gauss.phi]
    rw [hphi] at hsh
    simp only [Finset.univ_unique, Finset.prod_singleton] at hsh
    have hr0 : 0 ≤ rhoY σ hh co Z := (Real.exp_pos _).le
    by_cases hs : s ∈ Set.Ioi y
    · simp only [hcd, Set.indicator_of_mem hs, one_mul]
      rw [← ENNReal.ofReal_mul hr0, hsh, ENNReal.ofReal_mul hC]
    · simp [hcd, Set.indicator_of_notMem hs]
  simp only [hpt] at hc
  have hmeasH : Measurable fun Y : ι → ℝ => gaussianReal (∑ k, b k * Y k) (Gauss.sq0 t) (Set.Ioi y) := by
    simp_rw [gauss_Ioi_eq ht]
    refine Measurable.lintegral_prod_right' (f := fun q : (ι → ℝ) × ℝ =>
      (Set.Ioi y).indicator (fun _ => (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (Gauss.phi1 t (q.2 - ∑ k, b k * q.1 k))) ?_
    refine ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ?_)
    unfold Gauss.phi1 Gauss.rho; fun_prop
  rw [lint_Y hσ hh0 co hmeasH, lint_gauss_bt b ht hbt measurableSet_Ioi] at hc
  have hdom : ∀ z : ι → ℤ, (if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) *
      (if y < ∑ k, b k * Yof σ hh co z k then 1 else 0) else 0) ≤
      2 * (if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) *
        gaussianReal (∑ k, b k * YR σ hh co (fun k => z k) k) (Gauss.sq0 t) (Set.Ioi y) else 0) := by
    intro z
    split_ifs with h1 h2
    · rw [mul_one, ← mul_assoc, mul_comm 2, mul_assoc]
      exact le_mul_of_one_le_right bot_le (one_le_two_gauss ht h2)
    · simp
    · simp
  have hq := distQ_sum (hh := hh) hA hσ hh0 co W (fun Z => if y < ∑ k, b k * Yof σ hh co Z k then 1 else 0)
  have e : ∑' Z, (if y < ∑ k, b k * Yof σ hh co Z k then lawQ Ab σ hh co W Z else 0) =
      ∑' Z, lawQ Ab σ hh co W Z * (if y < ∑ k, b k * Yof σ hh co Z k then 1 else 0) :=
    tsum_congr fun Z => by split_ifs <;> simp
  rw [e, hq]
  have hx : (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) *
      (if y < ∑ k, b k * Yof σ hh co z k then 1 else 0) else 0) ≤ (2 * Bc) * (I * γ1 (Set.Ioi y)) := by
    calc _ ≤ ∑' z : ι → ℤ, 2 * (if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) *
          gaussianReal (∑ k, b k * YR σ hh co (fun k => z k) k) (Gauss.sq0 t) (Set.Ioi y) else 0) :=
          ENNReal.tsum_le_tsum hdom
      _ = 2 * ∑' z : ι → ℤ, (if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) *
          gaussianReal (∑ k, b k * YR σ hh co (fun k => z k) k) (Gauss.sq0 t) (Set.Ioi y) else 0) :=
          ENNReal.tsum_mul_left
      _ ≤ 2 * (Bc * (I * γ1 (Set.Ioi y))) := by gcongr
      _ = _ := by ring
  calc _ ≤ 2 * Bc * A⁻¹ * γ1 (Set.Ioi y) := ratio_le hA0 hI0 hIt ENNReal.ofReal_ne_top hx h1.1
    _ = 2 * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi y) := by rw [mul_assoc 2 Bc, hr.1]

end MomentMatching.Proof
end
