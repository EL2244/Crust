import MomentMatching.Proof.Shapes
import MomentMatching.Proof.Steps
/-! # Sums over cosets -/

set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
noncomputable def YR (σ : ι → ℝ) (hh : ℝ) (co Z : ι → ℝ) : ι → ℝ := fun k => (Z k + co k) / (√hh * σ k)

noncomputable def uQ (σ : ι → ℝ) (hh : ℝ) (r : K → ι → ℝ) (t : K → ℝ) : ι ⊕ K → ι → ℝ :=
  Sum.elim (fun k j => if j = k then 1 / (√hh * σ k) else 0) fun i j => r i j / (t i * (√hh * σ j))

noncomputable def βQ (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (r : K → ι → ℝ) (t : K → ℝ) (v : K → ℝ) :
    ι ⊕ K → ℝ :=
  Sum.elim (fun k => -co k / (√hh * σ k)) fun i => (v i - ∑ j, r i j * (co j / (√hh * σ j))) / t i

theorem lin_uQ_inl (σ : ι → ℝ) (hh : ℝ) (r : K → ι → ℝ) (t : K → ℝ) (k : ι) (Z : ι → ℝ) :
    lin (uQ σ hh r t (.inl k)) Z = Z k / (√hh * σ k) := by
  simp only [lin, uQ, Sum.elim_inl, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem lin_uQ_inr (σ : ι → ℝ) (hh : ℝ) (r : K → ι → ℝ) (t : K → ℝ) (i : K) (Z : ι → ℝ) :
    lin (uQ σ hh r t (.inr i)) Z = (∑ j, r i j * (Z j / (√hh * σ j))) / t i := by
  simp only [lin, uQ, Sum.elim_inr, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ht : t i = 0
  · simp [ht]
  by_cases hs : √hh * σ j = 0
  · simp [hs]
  field_simp

theorem ashapeQ (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (r : K → ι → ℝ) (t : K → ℝ) (v : K → ℝ)
    (ht : ∀ i, t i ≠ 0) (Z : ι → ℝ) :
    ashape (uQ σ hh r t) (βQ σ hh co r t v) Z =
      Real.exp (-(∑ k, YR σ hh co Z k ^ 2) / 2 - ∑ i, (v i - ∑ j, r i j * YR σ hh co Z j) ^ 2 / (2 * t i ^ 2)) := by
  unfold ashape
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [lin_uQ_inl, lin_uQ_inr, βQ, Sum.elim_inl, Sum.elim_inr]
  have e1 : ∀ k, (Z k / (√hh * σ k) - -co k / (√hh * σ k)) ^ 2 = YR σ hh co Z k ^ 2 := fun k => by
    unfold YR; ring
  have e2 : ∀ i, ((∑ j, r i j * (Z j / (√hh * σ j))) / t i - (v i - ∑ j, r i j * (co j / (√hh * σ j))) / t i) ^ 2 =
      (v i - ∑ j, r i j * YR σ hh co Z j) ^ 2 / t i ^ 2 := fun i => by
    have hY : ∑ j, r i j * YR σ hh co Z j = ∑ j, r i j * (Z j / (√hh * σ j)) + ∑ j, r i j * (co j / (√hh * σ j)) := by
      rw [← Finset.sum_add_distrib]; unfold YR
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hY, div_sub_div_same, div_pow]
    congr 1; ring
  simp only [e1, e2]
  have : ∑ i, (v i - ∑ j, r i j * YR σ hh co Z j) ^ 2 / (2 * t i ^ 2) =
      (∑ i, (v i - ∑ j, r i j * YR σ hh co Z j) ^ 2 / t i ^ 2) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by have := ht i; field_simp
  rw [this]; ring

theorem precQ {σ : ι → ℝ} {hh ϖ : ℝ} (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (hϖ : 0 < ϖ) {r : K → ι → ℝ}
    {t : K → ℝ} (ht : ∀ i, 0 < t i)
    (hb : 1 + ∑ i, (∑ j, r i j ^ 2) / t i ^ 2 ≤ 2 * hh / ϖ ^ 2) :
    (precOf (uQ σ hh r t)).PosDef ∧
      (diagonal (fun k => 1 / (ϖ / √2 * σ k) ^ 2) - precOf (uQ σ hh r t)).PosSemidef := by
  refine prec_ok _ _ (fun y hy => ?_) (fun y => ?_)
  · obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by by_contra hc; push Not at hc; exact hy (funext hc)
    rw [Fintype.sum_sum_type]
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (lin (uQ σ hh r t (.inl j)) y))
      (Finset.mem_univ k))
    rw [lin_uQ_inl]
    have := hσ k; have : 0 < √hh := Real.sqrt_pos.2 hh0
    positivity
  · set Y : ι → ℝ := fun j => y j / σ j with hY
    have hs : √hh ^ 2 = hh := Real.sq_sqrt hh0.le
    have hN : ∑ j, Y j ^ 2 = ∑ j, (y j / σ j) ^ 2 := rfl
    rw [Fintype.sum_sum_type]
    have h1 : ∑ k, lin (uQ σ hh r t (.inl k)) y ^ 2 = (∑ j, Y j ^ 2) / hh := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lin_uQ_inl, hY]; simp only
      have := hσ k; field_simp; rw [hs]
    have h2 : ∀ i, lin (uQ σ hh r t (.inr i)) y ^ 2 ≤ (∑ j, r i j ^ 2) / t i ^ 2 * ((∑ j, Y j ^ 2) / hh) := by
      intro i
      rw [lin_uQ_inr]
      have e : ∑ j, r i j * (y j / (√hh * σ j)) = (∑ j, r i j * Y j) / √hh := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        have := hσ j; have : 0 < √hh := Real.sqrt_pos.2 hh0
        simp only [hY]; field_simp
      rw [e, div_pow, div_pow, hs]
      have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (r i) Y
      have := ht i
      rw [div_div, div_mul_div_comm, mul_comm (t i ^ 2)]
      gcongr
    have h3 : ∑ k, y k ^ 2 * (1 / (ϖ / √2 * σ k) ^ 2) = 2 / ϖ ^ 2 * ∑ j, Y j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hσ k
      simp only [hY]
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    rw [h1, h3]
    have hsum : ∑ i, lin (uQ σ hh r t (.inr i)) y ^ 2 ≤ (∑ i, (∑ j, r i j ^ 2) / t i ^ 2) * ((∑ j, Y j ^ 2) / hh) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => h2 i
    have hY0 : 0 ≤ ∑ j, Y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc (∑ j, Y j ^ 2) / hh + ∑ i, lin (uQ σ hh r t (.inr i)) y ^ 2
        ≤ (1 + ∑ i, (∑ j, r i j ^ 2) / t i ^ 2) * ((∑ j, Y j ^ 2) / hh) := by nlinarith
      _ ≤ 2 * hh / ϖ ^ 2 * ((∑ j, Y j ^ 2) / hh) := by gcongr
      _ = 2 / ϖ ^ 2 * ∑ j, Y j ^ 2 := by field_simp

end
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]

theorem continuous_βQ_apply (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (r : K → ι → ℝ) (t : K → ℝ) (j : ι ⊕ K) :
    Continuous fun v : K → ℝ => βQ σ hh co r t v j := by
  rcases j with j | j
  · exact continuous_const
  · exact ((continuous_apply j).sub continuous_const).div_const _

theorem measurable_PhiQ {T : Type} [MeasurableSpace T] (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (r : K → ι → ℝ)
    (t : K → ℝ) {v : T → K → ℝ} (hv : Measurable v) :
    Measurable fun p : T × (ι → ℝ) => ashape (uQ σ hh r t) (βQ σ hh co r t (v p.1)) p.2 := by
  unfold ashape
  refine Real.measurable_exp.comp (Measurable.div_const (Measurable.neg (Finset.measurable_sum _ fun j _ =>
    Measurable.pow_const (Measurable.sub ?_ ?_) 2)) 2)
  · unfold lin
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)
  · exact (continuous_βQ_apply σ hh co r t j).measurable.comp (hv.comp measurable_fst)

theorem measurable_ashape_fix {J : Type} [Fintype J] (u : J → ι → ℝ) (β : J → ℝ) : Measurable (ashape u β) := by
  unfold ashape lin
  exact Real.measurable_exp.comp (((Finset.measurable_sum _ fun j _ =>
    ((Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)).sub
      measurable_const).pow_const 2).neg).div_const 2)

theorem cosetQ {G T : Type} [AddCommGroup G] [Fintype G] [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {hh ϖ ε : ℝ} (co : ι → ℝ) (r : K → ι → ℝ) (t : K → ℝ) (w : G)
    (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (hϖ : 0 < ϖ) (hε : 0 ≤ ε)
    (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε) (ht : ∀ i, 0 < t i)
    (hb : 1 + ∑ i, (∑ j, r i j ^ 2) / t i ^ 2 ≤ 2 * hh / ϖ ^ 2)
    (c : T → ℝ≥0∞) (v : T → K → ℝ) (hc : Measurable c) (hv : Measurable v) :
    ENNReal.ofReal ((1 - ε) / Fintype.card G) *
        ∫⁻ Z, ∫⁻ τ, c τ * ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) Z) ∂μ ≤
      (∑' z : ι → ℤ, if Ab z = w then
        ∫⁻ τ, c τ * ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) fun i => z i) ∂μ else 0) ∧
    (∑' z : ι → ℤ, if Ab z = w then
        ∫⁻ τ, c τ * ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) fun i => z i) ∂μ else 0) ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G) *
        ∫⁻ Z, ∫⁻ τ, c τ * ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) Z) ∂μ := by
  set Φ : T → (ι → ℝ) → ℝ≥0∞ := fun τ Z => c τ * ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) Z)
  have hΦ : Measurable (Function.uncurry Φ) := by
    exact (hc.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp (measurable_PhiQ σ hh co r t hv))
  refine mix_coset Ab w Φ hΦ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top fun τ => ?_
  have hp := precQ hσ hh0 hϖ ht hb (r := r)
  have hgs := gs_aff (uQ σ hh r t) (βQ σ hh co r t (v τ)) w hA (s0_pos hσ hϖ) hε hg hp.1 hp.2
  have e1 : (∑' z : ι → ℤ, if Ab z = w then Φ τ (fun i => z i) else 0) = c τ *
      ∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) fun i => z i)
        else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    split_ifs
    · rfl
    · rw [mul_zero]
  have e2 : ∫⁻ Z, Φ τ Z = c τ * ∫⁻ Z, ENNReal.ofReal (ashape (uQ σ hh r t) (βQ σ hh co r t (v τ)) Z) :=
    lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_ashape_fix _ _))
  rw [e1, e2]
  exact scale_bound _ ⟨hgs.1, hgs.2⟩

theorem map_affine_γ1 (s c : ℝ) :
    γ1.map (fun y => s * y - c) = gaussianReal (-c) (Gauss.sq0 s) := by
  have e : (fun y : ℝ => s * y - c) = (fun y => y + -c) ∘ fun y => s * y := by
    funext y; simp [sub_eq_add_neg]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · ring
  · ext; simp only [mul_one]; rfl
noncomputable def ZofY (σ : ι → ℝ) (hh : ℝ) (co Y : ι → ℝ) : ι → ℝ := fun k => √hh * σ k * Y k - co k

theorem YR_ZofY {σ : ι → ℝ} {hh : ℝ} (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (co Y : ι → ℝ) :
    YR σ hh co (ZofY σ hh co Y) = Y := by
  funext k
  unfold YR ZofY
  have := hσ k; have : 0 < √hh := Real.sqrt_pos.2 hh0
  field_simp; ring

theorem map_ZofY (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) :
    (Hermite.γ ι).map (ZofY σ hh co) = Gauss.Gd (fun k => -co k) (fun k => √hh * σ k) := by
  have h := measurePreserving_pi (fun _ : ι => γ1) (fun k => gaussianReal (-co k) (Gauss.sq0 (√hh * σ k)))
    (f := fun k y => √hh * σ k * y - co k) fun k => ⟨by fun_prop, map_affine_γ1 _ _⟩
  exact h.map_eq
noncomputable def rhoY (σ : ι → ℝ) (hh : ℝ) (co Z : ι → ℝ) : ℝ := Real.exp (-(∑ k, YR σ hh co Z k ^ 2) / 2)
noncomputable def I0 (σ : ι → ℝ) (hh : ℝ) : ℝ := ∏ k, (√hh * σ k * √(2 * Real.pi))

theorem I0_pos {σ : ι → ℝ} {hh : ℝ} (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) : 0 < I0 σ hh :=
  Finset.prod_pos fun k _ => by have := hσ k; have := Real.pi_pos; have : 0 < √hh := Real.sqrt_pos.2 hh0; positivity

theorem rhoY_eq_phi {σ : ι → ℝ} {hh : ℝ} (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (co Z : ι → ℝ) :
    rhoY σ hh co Z = I0 σ hh * Gauss.phi (fun k => √hh * σ k) (Z - fun k => -co k) := by
  unfold rhoY I0 Gauss.phi Gauss.phi1 Gauss.rho
  rw [← Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  have := hσ k; have := Real.pi_pos; have : 0 < √hh := Real.sqrt_pos.2 hh0
  unfold YR
  simp only [Pi.sub_apply, sub_neg_eq_add]
  field_simp

theorem lint_Y {σ : ι → ℝ} {hh : ℝ} (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (co : ι → ℝ) {H : (ι → ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ Z, ENNReal.ofReal (rhoY σ hh co Z) * H (YR σ hh co Z) = ENNReal.ofReal (I0 σ hh) * ∫⁻ Y, H Y ∂Hermite.γ ι := by
  have hYR : Measurable (YR σ hh co) := by unfold YR; fun_prop
  have hZY : Measurable (ZofY σ hh co) := by unfold ZofY; fun_prop
  have e1 : ∫⁻ Y, H Y ∂Hermite.γ ι = ∫⁻ Y, H (YR σ hh co (ZofY σ hh co Y)) ∂Hermite.γ ι := by
    simp_rw [YR_ZofY hσ hh0]
  have e2 : ∫⁻ Z, H (YR σ hh co Z) ∂((Hermite.γ ι).map (ZofY σ hh co)) = ∫⁻ Y, H (YR σ hh co (ZofY σ hh co Y)) ∂Hermite.γ ι :=
    lintegral_map (hH.comp hYR) hZY
  rw [e1, ← e2, map_ZofY,
    Gauss.Gd_eq_withDensity _ fun k => by have := hσ k; have : 0 < √hh := Real.sqrt_pos.2 hh0; positivity,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun x => ENNReal.ofReal (Gauss.phi (fun k => √hh * σ k) (x - fun k => -co k)))
      (ENNReal.measurable_ofReal.comp (by unfold Gauss.phi Gauss.phi1 Gauss.rho; fun_prop))
      (g := fun Z => H (YR σ hh co Z)) (hH.comp hYR), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun Z => ?_
  simp only [Pi.mul_apply]
  rw [rhoY_eq_phi hσ hh0, ENNReal.ofReal_mul (I0_pos hσ hh0).le]
  ring

end
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem distQ_sum {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {hh : ℝ}
    (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (co : ι → ℝ) (W : G)
    (H : (ι → ℤ) → ℝ≥0∞) :
    ∑' Z, lawQ Ab σ hh co W Z * H Z =
      (∑' Z : ι → ℤ, if Ab Z = W then ENNReal.ofReal (rhoY σ hh co fun k => Z k) * H Z else 0) *
        (∑' Z : ι → ℤ, if Ab Z = W then ENNReal.ofReal (rhoY σ hh co fun k => Z k) else 0)⁻¹ := by
  have hs : ∀ k, 0 < √hh * σ k := fun k => mul_pos (Real.sqrt_pos.2 hh0) (hσ k)
  set f : (ι → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (rho (fun k => √hh * σ k) fun i => (z i : ℝ) - (-co) i)
  have hf : ∀ z, f z = ENNReal.ofReal (rhoY σ hh co fun k => z k) := fun z => by
    simp only [f, rho, nsq, rhoY, YR, Pi.neg_apply, sub_neg_eq_add]
  have hW0 := Tilt.W_pos hs (-co)
  have hWt := Tilt.W_ne_top hs (-co)
  have hDG : DG (fun k => √hh * σ k) (-co) = wP f := rfl
  have hcond : lawQ Ab σ hh co W = wP fun z => if Ab z = W then f z else 0 := by
    unfold lawQ; rw [hDG]; exact Discrete.cond_wP hW0 hWt _
  obtain ⟨z0, hz0⟩ := hA W
  have hS0 : ∑' z, (if Ab z = W then f z else 0) ≠ 0 := by
    intro h
    have := (ENNReal.tsum_eq_zero.1 h) z0
    simp only [hz0, if_true, f, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  have hSt : ∑' z, (if Ab z = W then f z else 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hWt ?_
    unfold Tilt.W
    exact ENNReal.tsum_le_tsum fun z => by split_ifs <;> first | exact le_rfl | exact bot_le
  rw [hcond]
  simp only [Discrete.wP_apply hS0 hSt]
  rw [← ENNReal.tsum_mul_right]
  have e : ∀ z, (if Ab z = W then f z else 0) = if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) else 0 :=
    fun z => by rw [hf]
  simp only [e]
  refine tsum_congr fun z => ?_
  split_ifs <;> ring

noncomputable def cOf (a : κ → ι → ℝ) (x : κ → ι → ℝ) (i : κ) : ℝ :=
  ∑ k, a i k * (x i k - (∑ j, x j k) / Fintype.card κ)
noncomputable def tOf (a : κ → ι → ℝ) (i : κ) : ℝ := √(1 - ∑ k, a i k ^ 2)
noncomputable def rOf (a : κ → ι → ℝ) (i : κ) (k : ι) : ℝ := a i k / √(Fintype.card κ : ℝ)

theorem uOf_eq (a : κ → ι → ℝ) (Y : ι → ℝ) (x : κ → ι → ℝ) (ξ : κ → ℝ) (i : κ) :
    uOf a Y x ξ i = tOf a i * ξ i + (∑ k, rOf a i k * Y k + cOf a x i) := by
  simp only [uOf, tOf, rOf, cOf, Finset.sum_div]
  have : ∑ k, a i k * Y k / √(Fintype.card κ : ℝ) = ∑ k, a i k / √(Fintype.card κ : ℝ) * Y k :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

theorem map_affine_γ1' (s m : ℝ) : γ1.map (fun y => s * y + m) = gaussianReal m (Gauss.sq0 s) := by
  have h := map_affine_γ1 s (-m)
  simp only [sub_neg_eq_add, neg_neg] at h
  exact h

theorem lint_xi {t : κ → ℝ} (ht : ∀ i, 0 < t i) (m : κ → ℝ) {g : (κ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, g (fun i => t i * ξ i + m i) ∂Hermite.γ κ = ∫⁻ u, g u * ENNReal.ofReal (Gauss.phi t (u - m)) := by
  have hmp := measurePreserving_pi (fun _ : κ => γ1) (fun i => gaussianReal (m i) (Gauss.sq0 (t i)))
    (f := fun i y => t i * y + m i) fun i => ⟨by fun_prop, map_affine_γ1' _ _⟩
  have hmeas : Measurable fun ξ : κ → ℝ => fun i => t i * ξ i + m i := by fun_prop
  have e : ∫⁻ ξ, g (fun i => t i * ξ i + m i) ∂Hermite.γ κ = ∫⁻ u, g u ∂((Hermite.γ κ).map fun ξ i => t i * ξ i + m i) :=
    (lintegral_map hg hmeas).symm
  rw [e]
  change ∫⁻ u, g u ∂((Measure.pi fun _ : κ => γ1).map fun ξ i => t i * ξ i + m i) = _
  rw [hmp.map_eq]
  change ∫⁻ u, g u ∂(Gauss.Gd m t) = _
  rw [Gauss.Gd_eq_withDensity m ht,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun x => ENNReal.ofReal (Gauss.phi t (x - m)))
      (ENNReal.measurable_ofReal.comp (by unfold Gauss.phi Gauss.phi1 Gauss.rho; fun_prop)) hg]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]; ring

theorem rho_phi_shape {K : Type} [Fintype K] (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (r : K → ι → ℝ) {t : K → ℝ}
    (ht : ∀ i, 0 < t i) (v : K → ℝ) (Z : ι → ℝ) :
    rhoY σ hh co Z * Gauss.phi t (fun i => v i - ∑ j, r i j * YR σ hh co Z j) =
      (∏ i, (t i * √(2 * Real.pi))⁻¹) * ashape (uQ σ hh r t) (βQ σ hh co r t v) Z := by
  rw [ashapeQ σ hh co r t v (fun i => (ht i).ne') Z]
  unfold rhoY Gauss.phi Gauss.phi1 Gauss.rho
  have e1 : Real.exp (-(∑ k, YR σ hh co Z k ^ 2) / 2 - ∑ i, (v i - ∑ j, r i j * YR σ hh co Z j) ^ 2 / (2 * t i ^ 2)) =
      Real.exp (-(∑ k, YR σ hh co Z k ^ 2) / 2) *
        ∏ i, Real.exp (-(v i - ∑ j, r i j * YR σ hh co Z j) ^ 2 / (2 * t i ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, Finset.prod_div_distrib, Finset.prod_inv_distrib]
  ring

end
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def muT (ι κ : Type) [Fintype ι] [Fintype κ] : Measure ((κ → ι → ℝ) × (κ → ℝ)) :=
  (Measure.pi fun _ : κ => Hermite.γ ι).prod volume

instance : SFinite (muT ι κ) := by
  unfold muT
  have h1 : SFinite (Measure.pi fun _ : κ => Hermite.γ ι) := inferInstance
  have h2 : SFinite (volume : Measure (κ → ℝ)) := inferInstance
  exact Measure.prod.instSFinite

noncomputable def Aτ (a : κ → ι → ℝ) (g : (κ → ℝ) → ℝ≥0∞) (τ : (κ → ι → ℝ) × (κ → ℝ)) (Y : ι → ℝ) : ℝ≥0∞ :=
  g τ.2 * ENNReal.ofReal (Gauss.phi (tOf a) fun i => (τ.2 i - cOf a τ.1 i) - ∑ j, rOf a i j * Y j)

theorem measurable_Aτ (a : κ → ι → ℝ) {g : (κ → ℝ) → ℝ≥0∞} (hg : Measurable g) (Y : ι → ℝ) :
    Measurable fun τ : (κ → ι → ℝ) × (κ → ℝ) => Aτ a g τ Y := by
  unfold Aτ Gauss.phi Gauss.phi1 Gauss.rho cOf
  refine (hg.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ?_)
  fun_prop

theorem tOf_pos {a : κ → ι → ℝ} (ha : ∀ i, ∑ k, a i k ^ 2 < 1) (i : κ) : 0 < tOf a i :=
  Real.sqrt_pos.2 (by linarith [ha i])

theorem Fg_eq_A (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 < 1) {g : (κ → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (Y : ι → ℝ) : Fg a g Y = ∫⁻ τ, Aτ a g τ Y ∂muT ι κ := by
  unfold Fg cpl muT
  rw [lintegral_prod (fun p => g (uOf a Y p.1 p.2))
      (hg.comp (Measurable.of_eval fun i => by unfold uOf; fun_prop)).aemeasurable,
    lintegral_prod (fun τ => Aτ a g τ Y) (measurable_Aτ a hg Y).aemeasurable]
  refine lintegral_congr fun x => ?_
  have e : ∀ ξ : κ → ℝ, uOf a Y x ξ = fun i => tOf a i * ξ i + (∑ k, rOf a i k * Y k + cOf a x i) :=
    fun ξ => funext fun i => uOf_eq a Y x ξ i
  simp only [e]
  rw [lint_xi (tOf_pos ha) _ hg]
  refine lintegral_congr fun u => ?_
  unfold Aτ
  congr 3
  funext i
  simp only [Pi.sub_apply]
  ring

theorem rho_Aτ (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 < 1)
    (g : (κ → ℝ) → ℝ≥0∞) (τ : (κ → ι → ℝ) × (κ → ℝ)) (Z : ι → ℝ) :
    ENNReal.ofReal (rhoY σ hh co Z) * Aτ a g τ (YR σ hh co Z) =
      g τ.2 * ENNReal.ofReal (∏ i, (tOf a i * √(2 * Real.pi))⁻¹) *
        ENNReal.ofReal (ashape (uQ σ hh (rOf a) (tOf a)) (βQ σ hh co (rOf a) (tOf a)
          fun i => τ.2 i - cOf a τ.1 i) Z) := by
  unfold Aτ
  have hC : 0 ≤ ∏ i, (tOf a i * √(2 * Real.pi))⁻¹ :=
    Finset.prod_nonneg fun i _ => by have := tOf_pos ha i; positivity
  have hr : 0 ≤ rhoY σ hh co Z := (Real.exp_pos _).le
  rw [mul_left_comm, ← ENNReal.ofReal_mul hr,
    rho_phi_shape σ hh co (rOf a) (tOf_pos ha) (fun i => τ.2 i - cOf a τ.1 i) Z,
    ENNReal.ofReal_mul hC]
  ring

theorem rho_Fg (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 < 1)
    {g : (κ → ℝ) → ℝ≥0∞} (hg : Measurable g) (Z : ι → ℝ) :
    ENNReal.ofReal (rhoY σ hh co Z) * Fg a g (YR σ hh co Z) =
      ∫⁻ τ, g τ.2 * ENNReal.ofReal (∏ i, (tOf a i * √(2 * Real.pi))⁻¹) *
        ENNReal.ofReal (ashape (uQ σ hh (rOf a) (tOf a)) (βQ σ hh co (rOf a) (tOf a)
          fun i => τ.2 i - cOf a τ.1 i) Z) ∂muT ι κ := by
  rw [Fg_eq_A a ha hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun τ => rho_Aτ σ hh co a ha g τ Z

end
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
instance instProbCpl : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance

theorem measurable_Fg (a : κ → ι → ℝ) {g : (κ → ℝ) → ℝ≥0∞} (hg : Measurable g) : Measurable (Fg a g) := by
  unfold Fg
  have : Measurable fun q : (ι → ℝ) × ((κ → ι → ℝ) × (κ → ℝ)) => g (uOf a q.1 q.2.1 q.2.2) :=
    hg.comp (Measurable.of_eval fun i => by unfold uOf; fun_prop)
  exact this.lintegral_prod_right'

theorem Fg_one (a : κ → ι → ℝ) (Y : ι → ℝ) : Fg a (fun _ => 1) Y = 1 := by
  unfold Fg
  simp

theorem sum_rt_le {a : κ → ι → ℝ} {ϖ : ℝ} (hϖ : 0 < ϖ) (hϖ1 : ϖ < 1) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1 - ϖ ^ 2) :
    ∑ i, (∑ k, rOf a i k ^ 2) / tOf a i ^ 2 ≤ (1 - ϖ ^ 2) / ϖ ^ 2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have : ϖ ^ 2 < 1 := by nlinarith
    have : 0 < ϖ ^ 2 := by positivity
    exact div_nonneg (by linarith) this.le
  have hh : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hϖ2 : 0 < ϖ ^ 2 := by positivity
  have hterm : ∀ i, (∑ k, rOf a i k ^ 2) / tOf a i ^ 2 ≤ (1 - ϖ ^ 2) / ϖ ^ 2 / Fintype.card κ := by
    intro i
    have hx := ha i
    set x := ∑ k, a i k ^ 2 with hxd
    have hx0 : 0 ≤ x := Finset.sum_nonneg fun k _ => sq_nonneg _
    have ht : tOf a i ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    have hr : ∑ k, rOf a i k ^ 2 = x / Fintype.card κ := by
      show ∑ k, (a i k / √(Fintype.card κ : ℝ)) ^ 2 = x / Fintype.card κ
      rw [hxd, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [div_pow, Real.sq_sqrt hh.le]
    rw [ht, hr]
    have h1 : 0 < 1 - x := by linarith
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ i, (∑ k, rOf a i k ^ 2) / tOf a i ^ 2 ≤ ∑ _i : κ, (1 - ϖ ^ 2) / ϖ ^ 2 / Fintype.card κ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (1 - ϖ ^ 2) / ϖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

end
end MomentMatching.Proof
