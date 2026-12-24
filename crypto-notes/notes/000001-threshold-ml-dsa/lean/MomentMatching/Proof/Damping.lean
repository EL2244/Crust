import MomentMatching.Proof.Coupling
/-! # Each further signer damps the Hermite coefficients -/

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
noncomputable def Sg (ρ : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ ζ, g (z + √(1 - ρ ^ 2) * ζ) ∂γ1

theorem measurable_Sg (ρ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (Sg ρ g) := by
  have h : StronglyMeasurable fun p : ℝ × ℝ => g (p.1 + √(1 - ρ ^ 2) * p.2) :=
    (hg.comp (by fun_prop)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := γ1)).measurable

theorem lintegral_pi_prod {S : Type} [Fintype S] (f : S → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Hermite.γ S) = ∏ i, ∫⁻ t, f i t ∂γ1 := by
  have hind : iIndepFun (fun i (x : S → ℝ) => f i (x i)) (Hermite.γ S) :=
    iIndepFun_pi (μ := fun _ : S => γ1) (X := f) fun i => (hf i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun i => (hf i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval (fun _ : S => γ1) i).lintegral_comp (hf i)

theorem EJ_eq (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty) (Y : ι → ℝ)
    (g : κ → ℝ → ℝ) (K k : ℝ) (hk : 0 ≤ k) (hg : ∀ i u, |g i u| ≤ K * Real.exp (k * |u|))
    (hm : ∀ i, Measurable (g i)) :
    ∫ p, ∏ i ∈ J, g i (uOf a Y p.1 p.2 i) ∂cpl ι κ =
      ∫ q, ∏ i : J, Sg (rhoJ κ J) (g i) (muOf a Y i + rhoJ κ J * wJ a J q i) ∂cpl ι J := by
  have : Nonempty κ := ⟨hJ.choose⟩
  have : IsProbabilityMeasure (cpl ι J) := by unfold cpl; infer_instance
  set F : (J → ℝ) → ℝ := fun z => ∏ i : J, g i (z i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  have hmL : Measurable fun p : (κ → ι → ℝ) × (κ → ℝ) => fun i : J => uOf a Y p.1 p.2 i :=
    Measurable.of_eval fun i => meas_uOf a Y i
  have hmR : Measurable (decJ a J Y) := by
    refine Measurable.of_eval fun i => ?_
    unfold decJ wJ
    have := meas_uOf (aJ a J) 0 i
    fun_prop
  have e1 : ∫ p, ∏ i ∈ J, g i (uOf a Y p.1 p.2 i) ∂cpl ι κ =
      ∫ p, F (fun i : J => uOf a Y p.1 p.2 i) ∂cpl ι κ := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F]
    exact (Finset.prod_coe_sort J (fun i => g i (uOf a Y p.1 p.2 i))).symm
  rw [e1, ← integral_map hmL.aemeasurable hF.aestronglyMeasurable, dist1 a ha J hJ Y,
    integral_map hmR.aemeasurable hF.aestronglyMeasurable]
  rw [integral_prod _ (integrable_prod_dec a ha J hJ Y g K k hk hg hm)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [decJ]
  exact integral_fintype_prod_eq_prod (f := fun (i : J) (ζ : ℝ) =>
    g i (muOf a Y i + rhoJ κ J * wJ a J q i + √(1 - rhoJ κ J ^ 2) * ζ))

theorem EJ_L2 (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty)
    (g : κ → ℝ → ℝ) (K k : ℝ) (hk : 0 ≤ k) (hg : ∀ i u, |g i u| ≤ K * Real.exp (k * |u|))
    (hm : ∀ i, Measurable (g i)) :
    ∫⁻ Y, ENNReal.ofReal ((∫ p, ∏ i ∈ J, g i (uOf a Y p.1 p.2 i) ∂cpl ι κ) ^ 2) ∂Hermite.γ ι ≤
      ∏ i ∈ J, ∫⁻ x, ENNReal.ofReal (Tr (rhoJ κ J) (g i) x ^ 2) ∂γ1 := by
  have : Nonempty κ := ⟨hJ.choose⟩
  have : IsProbabilityMeasure (cpl ι J) := by unfold cpl; infer_instance
  set ρ := rhoJ κ J
  set H : (J → ℝ) → ℝ≥0∞ := fun z => ∏ i : J, ENNReal.ofReal (Sg ρ (g i) (z i) ^ 2)
  have hH : Measurable H := Finset.measurable_prod _ fun i _ =>
    ENNReal.measurable_ofReal.comp (((measurable_Sg ρ (hm i)).comp (measurable_pi_apply i)).pow_const 2)
  set φ2 : (ι → ℝ) × ((J → ι → ℝ) × (J → ℝ)) → (J → ℝ) := fun yq i => muOf a yq.1 i + ρ * wJ a J yq.2 i
  have hφ2 : Measurable φ2 := by
    refine Measurable.of_eval fun i => ?_
    simp only [φ2]
    unfold muOf wJ
    have := meas_uOf (aJ a J) 0 i
    fun_prop
  have step1 : ∀ Y, ENNReal.ofReal ((∫ p, ∏ i ∈ J, g i (uOf a Y p.1 p.2 i) ∂cpl ι κ) ^ 2) ≤
      ∫⁻ q, H (φ2 (Y, q)) ∂cpl ι J := by
    intro Y
    rw [EJ_eq a ha J hJ Y g K k hk hg hm]
    set f : (J → ι → ℝ) × (J → ℝ) → ℝ := fun q => ∏ i : J, Sg ρ (g i) (muOf a Y i + ρ * wJ a J q i)
    have hfm : Measurable f := by
      refine Finset.measurable_prod _ fun i _ => (measurable_Sg ρ (hm i)).comp ?_
      unfold muOf wJ
      have := meas_uOf (aJ a J) 0 i
      fun_prop
    have h1 : ENNReal.ofReal ((∫ q, f q ∂cpl ι J) ^ 2) = ‖∫ q, f q ∂cpl ι J‖ₑ ^ (2 : ℝ) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [Real.rpow_two, sq_abs]
    have h2 : ‖∫ q, f q ∂cpl ι J‖ₑ ^ (2 : ℝ) ≤ (∫⁻ q, ‖f q‖ₑ ∂cpl ι J) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm f) (by norm_num)
    have h3 : (∫⁻ q, ‖f q‖ₑ ∂cpl ι J) ^ (2 : ℝ) ≤ ∫⁻ q, ‖f q‖ₑ ^ (2 : ℝ) ∂cpl ι J :=
      Renyi.lintegral_rpow_le (by norm_num) (by simp) hfm.enorm
    refine h1.le.trans (h2.trans (h3.trans (le_of_eq (lintegral_congr fun q => ?_))))
    simp only [H, φ2, f]
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun i _ => sq_nonneg _)]
  refine (lintegral_mono step1).trans (le_of_eq ?_)
  rw [← lintegral_prod (f := fun yq => H (φ2 yq)) ((hH.comp hφ2).aemeasurable), ← lintegral_map hH hφ2]
  have hlaw : ((Hermite.γ ι).prod (cpl ι J)).map φ2 = (Hermite.γ J).map (fun x => fun i => ρ * x i) := dist2 a ha J hJ
  rw [hlaw, lintegral_map hH (by fun_prop)]
  simp only [H]
  rw [lintegral_pi_prod (fun (i : J) (x : ℝ) => ENNReal.ofReal (Sg ρ (g i) (ρ * x) ^ 2))
    fun i => ENNReal.measurable_ofReal.comp (((measurable_Sg ρ (hm i)).comp (measurable_const_mul ρ)).pow_const 2)]
  rw [← Finset.prod_coe_sort J]
  rfl

theorem enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]

theorem lp2_eq {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm' f 2 μ := by
  rw [eLpNorm'_eq_lintegral_enorm]
  simp only [enorm_rpow_two]

theorem lp2_eq_eLpNorm {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm f 2 μ := by
  rw [lp2_eq, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf, ENNReal.toReal_ofNat]

theorem lp2_le_eLpNorm {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (lp2_eq_eLpNorm μ f hf).le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

theorem sm_EJ (a : κ → ι → ℝ) (J : Finset κ) (g : κ → ℝ → ℝ) (hm : ∀ i, Measurable (g i)) :
    StronglyMeasurable fun Y : ι → ℝ => ∫ p, ∏ i ∈ J, g i (uOf a Y p.1 p.2 i) ∂cpl ι κ := by
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  have h : StronglyMeasurable fun yp : (ι → ℝ) × ((κ → ι → ℝ) × (κ → ℝ)) =>
      ∏ i ∈ J, g i (uOf a yp.1 yp.2.1 yp.2.2 i) := by
    refine Measurable.stronglyMeasurable (Finset.measurable_prod _ fun i _ => (hm i).comp ?_)
    unfold uOf; fun_prop
  exact h.integral_prod_right'

theorem EJ_eLp (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty)
    (g : κ → ℝ → ℝ) (K k : ℝ) (hk : 0 ≤ k) (hg : ∀ i u, |g i u| ≤ K * Real.exp (k * |u|))
    (hm : ∀ i, Measurable (g i)) :
    eLpNorm (fun Y => ∫ p, ∏ i ∈ J, g i (uOf a Y p.1 p.2 i) ∂cpl ι κ) 2 (Hermite.γ ι) ≤
      ∏ i ∈ J, n2 (Tr (rhoJ κ J) (g i)) := by
  rw [← lp2_eq_eLpNorm _ _ (sm_EJ a J g hm).aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow (EJ_L2 a ha J hJ g K k hk hg hm) (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.prod_rpow_of_nonneg (by norm_num)]
  rfl

theorem sum_nonempty_card (f : ℕ → ℝ≥0∞) :
    ∑ J ∈ (Finset.univ : Finset κ).powerset.erase ∅, f J.card =
      ∑ r ∈ Finset.Icc 1 (Fintype.card κ), ((Fintype.card κ).choose r : ℝ≥0∞) * f r := by
  set g : ℕ → ℝ≥0∞ := fun r => if r = 0 then 0 else f r
  have e1 : ∑ J ∈ (Finset.univ : Finset κ).powerset.erase ∅, f J.card =
      ∑ J ∈ (Finset.univ : Finset κ).powerset, g J.card := by
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
    simp only [g, Finset.card_empty, if_true, add_zero]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have : J ≠ ∅ := Finset.ne_of_mem_erase hJ
    simp [Finset.card_eq_zero, this]
  rw [e1, Finset.sum_powerset_apply_card, Finset.card_univ, Finset.sum_range_succ']
  simp only [g, if_true, smul_zero, add_zero, Nat.succ_ne_zero, if_false, nsmul_eq_mul]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun r => ((Fintype.card κ).choose r : ℝ≥0∞) * f r) 0
    (Fintype.card κ) 1]
  congr 1

theorem expB_nonneg {f : ℝ → ℝ} (hf : ExpB f) : ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ u, |f u| ≤ K * Real.exp (k * |u|) := by
  obtain ⟨K, k, h⟩ := hf
  have hK : 0 ≤ K := by
    have := h 0
    have h1 := abs_nonneg (f 0)
    have h2 := Real.exp_pos (k * |(0:ℝ)|)
    nlinarith
  refine ⟨K, max k 0, hK, le_max_right _ _, fun u => (h u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hK

theorem expB_add {f g : ℝ → ℝ} (hf : ExpB f) (hg : ExpB g) : ExpB fun u => f u + g u := by
  obtain ⟨K1, k1, hK1, hk1, h1⟩ := expB_nonneg hf
  obtain ⟨K2, k2, hK2, hk2, h2⟩ := expB_nonneg hg
  refine ⟨K1 + K2, max k1 k2, fun u => (abs_add_le _ _).trans ?_⟩
  have e1 : Real.exp (k1 * |u|) ≤ Real.exp (max k1 k2 * |u|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have e2 : Real.exp (k2 * |u|) ≤ Real.exp (max k1 k2 * |u|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  nlinarith [h1 u, h2 u, mul_le_mul_of_nonneg_left e1 hK1, mul_le_mul_of_nonneg_left e2 hK2]

theorem expB_neg {f : ℝ → ℝ} (hf : ExpB f) : ExpB fun u => -f u := by
  obtain ⟨K, k, h⟩ := hf; exact ⟨K, k, fun u => by rw [abs_neg]; exact h u⟩

theorem expB_family {S : Type} [Fintype S] (g : S → ℝ → ℝ) (hg : ∀ s, ExpB (g s)) :
    ∃ K k : ℝ, 0 ≤ k ∧ ∀ s u, |g s u| ≤ K * Real.exp (k * |u|) := by
  choose K k hK hk h using fun s => expB_nonneg (hg s)
  refine ⟨∑ s, K s, ∑ s, k s, Finset.sum_nonneg fun s _ => hk s, fun s u => (h s u).trans ?_⟩
  refine mul_le_mul (Finset.single_le_sum (fun s _ => hK s) (Finset.mem_univ s))
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun s _ => hk s) (Finset.mem_univ s))
      (abs_nonneg _))) (Real.exp_pos _).le (Finset.sum_nonneg fun s _ => hK s)

theorem F_sub_one (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (δ : ℝ → ℝ) (hδ : Measurable δ)
    (hb : ExpB δ) (Y : ι → ℝ) :
    FgR a (prodR fun u => 1 + δ u) Y - 1 =
      ∑ J ∈ (Finset.univ : Finset κ).powerset.erase ∅, ∫ p, ∏ i ∈ J, δ (uOf a Y p.1 p.2 i) ∂cpl ι κ := by
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  obtain ⟨K, k, hK, hk, h⟩ := expB_nonneg hb
  have hint : ∀ J : Finset κ, Integrable (fun p : (κ → ι → ℝ) × (κ → ℝ) => ∏ i ∈ J, δ (uOf a Y p.1 p.2 i))
      (cpl ι κ) := fun J => integrable_prod_uOf a ha Y J (fun _ => δ) K k hk (fun _ => h) fun _ => hδ
  unfold FgR prodR
  have e : ∀ p : (κ → ι → ℝ) × (κ → ℝ), ∏ i, (1 + δ (uOf a Y p.1 p.2 i)) =
      ∑ J ∈ (Finset.univ : Finset κ).powerset, ∏ i ∈ J, δ (uOf a Y p.1 p.2 i) := fun p =>
    Finset.prod_one_add _
  simp_rw [e]
  rw [integral_finset_sum _ fun J _ => hint J, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
  simp

theorem damp_one (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (δ : ℝ → ℝ) (hδ : Measurable δ)
    (hb : ExpB δ) :
    (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR fun u => 1 + δ u) Y - 1) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 (Fintype.card κ), ((Fintype.card κ).choose r : ℝ≥0∞) *
        n2 (Tr (ρr (Fintype.card κ) r) δ) ^ r := by
  obtain ⟨K, k, hK, hk, h⟩ := expB_nonneg hb
  refine (lp2_le_eLpNorm _ _).trans ?_
  have e : (fun Y => FgR a (prodR fun u => 1 + δ u) Y - 1) =
      ∑ J ∈ (Finset.univ : Finset κ).powerset.erase ∅, fun Y => ∫ p, ∏ i ∈ J, δ (uOf a Y p.1 p.2 i) ∂cpl ι κ := by
    funext Y; rw [F_sub_one a ha δ hδ hb Y, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  rw [← sum_nonempty_card]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hJ)
  refine (EJ_eLp a ha J hJne (fun _ => δ) K k hk (fun _ => h) fun _ => hδ).trans (le_of_eq ?_)
  rw [Finset.prod_const]
  rfl

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem integrable_affine {g : ℝ → ℝ} (hg : Measurable g) (hb : ExpB g) (x c : ℝ) :
    Integrable (fun ξ => g (x + c * ξ)) γ1 := by
  obtain ⟨K, k, hK, hk, h⟩ := expB_nonneg hb
  refine ((Hermite.integrable_exp_abs (k * |c|)).const_mul (K * Real.exp (k * |x|))).mono'
    (hg.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs]
  refine (h _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have := abs_add_le x (c * ξ)
  rw [abs_mul] at this
  nlinarith

theorem abs_Tr_le (ρ : ℝ) {E B : ℝ → ℝ} (_hE : Measurable E) (hB : Measurable B) (hbB : ExpB B)
    (h : ∀ u, |E u| ≤ B u) (x : ℝ) : |Tr ρ E x| ≤ Tr ρ B x := by
  unfold Tr
  refine (abs_integral_le_integral_abs).trans ?_
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_affine hB hbB _ _) (ae_of_all _ fun ξ => h _)

theorem n2_mono {f g : ℝ → ℝ} (h : ∀ x, |f x| ≤ |g x|) : n2 f ≤ n2 g := by
  unfold n2
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  rw [← sq_abs (f x), ← sq_abs (g x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

theorem Tr_expB (ρ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (hb : ExpB g) : ExpB (Tr ρ g) := by
  obtain ⟨K, k, hK, hk, h⟩ := expB_nonneg hb
  set c := √(1 - ρ ^ 2)
  refine ⟨K * ∫ ξ, Real.exp (k * |c| * |ξ|) ∂γ1, k * |ρ|, fun x => ?_⟩
  unfold Tr
  refine (abs_integral_le_integral_abs).trans ?_
  have hi := Hermite.integrable_exp_abs (k * |c|)
  calc ∫ ξ, |g (ρ * x + c * ξ)| ∂γ1 ≤ ∫ ξ, K * Real.exp (k * |ρ| * |x|) * Real.exp (k * |c| * |ξ|) ∂γ1 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul _)
          (ae_of_all _ fun ξ => (h _).trans ?_)
        beta_reduce
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
        have := abs_add_le (ρ * x) (c * ξ)
        rw [abs_mul, abs_mul] at this
        nlinarith
    _ = K * (∫ ξ, Real.exp (k * |c| * |ξ|) ∂γ1) * Real.exp (k * |ρ| * |x|) := by
        rw [integral_const_mul]; ring

theorem n2_lt_top {f : ℝ → ℝ} (_hf : Measurable f) (hb : ExpB f) : n2 f ≠ ∞ := by
  obtain ⟨K, k, hK, hk, h⟩ := expB_nonneg hb
  unfold n2
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lt_top_iff_ne_top.1 ?_)
  have hi := (Hermite.integrable_exp_abs (2 * k)).const_mul (K ^ 2)
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (?_ : f x ^ 2 ≤ K ^ 2 * Real.exp (2 * k * |x|)))
    (hi.lintegral_lt_top)
  rw [← sq_abs]
  calc |f x| ^ 2 ≤ (K * Real.exp (k * |x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = K ^ 2 * Real.exp (2 * k * |x|) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

theorem prod_ite_sub {R : Type} [CommMonoid R] (J T : Finset κ) (hT : T ⊆ J) (x y : κ → R) :
    ∏ i ∈ J, (if i ∈ T then x i else y i) = (∏ i ∈ T, x i) * ∏ i ∈ J \ T, y i := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i; simp [Finset.mem_sdiff]

theorem prod_add_sub (J : Finset κ) (δ E : κ → ℝ) :
    ∏ i ∈ J, (δ i + E i) - ∏ i ∈ J, δ i =
      ∑ T ∈ J.powerset.erase ∅, ∏ i ∈ J, (if i ∈ T then E i else δ i) := by
  have h1 : ∏ i ∈ J, (δ i + E i) = ∑ T ∈ J.powerset, ∏ i ∈ J, (if i ∈ T then E i else δ i) := by
    rw [show (fun i => δ i + E i) = fun i => E i + δ i from funext fun i => add_comm _ _, Finset.prod_add]
    exact Finset.sum_congr rfl fun T hT => (prod_ite_sub J T (Finset.mem_powerset.1 hT) E δ).symm
  rw [h1, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset J)]
  simp

theorem sum_ite_pow (J : Finset κ) (N d : ℝ≥0∞) (hN : N ≠ ∞) :
    ∑ T ∈ J.powerset.erase ∅, ∏ i ∈ J, (if i ∈ T then d else N) = (N + d) ^ J.card - N ^ J.card := by
  have h1 : (N + d) ^ J.card = ∑ T ∈ J.powerset, ∏ i ∈ J, (if i ∈ T then d else N) := by
    rw [← Finset.prod_const, show (fun _ : κ => N + d) = fun _ => d + N from funext fun _ => add_comm _ _]
    rw [Finset.prod_add]
    exact Finset.sum_congr rfl fun T hT => (prod_ite_sub J T (Finset.mem_powerset.1 hT) _ _).symm
  rw [h1, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset J)]
  simp only [Finset.notMem_empty, if_false, Finset.prod_const]
  rw [ENNReal.add_sub_cancel_right (ENNReal.pow_ne_top hN)]

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def gT (T : Finset κ) (δ E : ℝ → ℝ) : κ → ℝ → ℝ := fun i => if i ∈ T then E else δ

theorem F_pert (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (δ E : ℝ → ℝ)
    (hδ : Measurable δ) (hE : Measurable E) (hbδ : ExpB δ) (hbE : ExpB E) (Y : ι → ℝ) :
    FgR a (prodR fun u => 1 + (δ u + E u)) Y - FgR a (prodR fun u => 1 + δ u) Y =
      ∑ J ∈ (Finset.univ : Finset κ).powerset, ∑ T ∈ J.powerset.erase ∅,
        ∫ p, ∏ i ∈ J, gT T δ E i (uOf a Y p.1 p.2 i) ∂cpl ι κ := by
  obtain ⟨K, k, hk, hK⟩ := expB_family (fun b : Bool => if b then E else δ) fun b => by
    cases b <;> simp [hbδ, hbE]
  have hKE : ∀ u, |E u| ≤ K * Real.exp (k * |u|) := fun u => by simpa using hK true u
  have hKδ : ∀ u, |δ u| ≤ K * Real.exp (k * |u|) := fun u => by simpa using hK false u
  obtain ⟨K2, k2, hk2, hK2⟩ := expB_family (fun _ : Unit => fun u => δ u + E u) fun _ => expB_add hbδ hbE
  have hgT : ∀ (T : Finset κ) (i : κ) (u : ℝ), |gT T δ E i u| ≤ K * Real.exp (k * |u|) := fun T i u => by
    unfold gT; split_ifs; exacts [hKE u, hKδ u]
  have hmT : ∀ (T : Finset κ) (i : κ), Measurable (gT T δ E i) := fun T i => by unfold gT; split_ifs; exacts [hE, hδ]
  have i1 : ∀ J : Finset κ, Integrable (fun p : (κ → ι → ℝ) × (κ → ℝ) => ∏ i ∈ J, (δ + E) (uOf a Y p.1 p.2 i))
      (cpl ι κ) := fun J =>
    integrable_prod_uOf a ha Y J (fun _ => δ + E) K2 k2 hk2 (fun _ u => hK2 () u) fun _ => hδ.add hE
  have i2 : ∀ J : Finset κ, Integrable (fun p : (κ → ι → ℝ) × (κ → ℝ) => ∏ i ∈ J, δ (uOf a Y p.1 p.2 i))
      (cpl ι κ) := fun J => integrable_prod_uOf a ha Y J (fun _ => δ) K k hk (fun _ => hKδ) fun _ => hδ
  have i3 : ∀ J T : Finset κ, Integrable (fun p : (κ → ι → ℝ) × (κ → ℝ) =>
      ∏ i ∈ J, gT T δ E i (uOf a Y p.1 p.2 i)) (cpl ι κ) := fun J T =>
    integrable_prod_uOf a ha Y J (gT T δ E) K k hk (hgT T) (hmT T)
  unfold FgR prodR
  have e1 : ∀ p : (κ → ι → ℝ) × (κ → ℝ), ∏ i, (1 + (δ (uOf a Y p.1 p.2 i) + E (uOf a Y p.1 p.2 i))) =
      ∑ J ∈ (Finset.univ : Finset κ).powerset, ∏ i ∈ J, (δ + E) (uOf a Y p.1 p.2 i) := fun p =>
    Finset.prod_one_add _
  have e2 : ∀ p : (κ → ι → ℝ) × (κ → ℝ), ∏ i, (1 + δ (uOf a Y p.1 p.2 i)) =
      ∑ J ∈ (Finset.univ : Finset κ).powerset, ∏ i ∈ J, δ (uOf a Y p.1 p.2 i) := fun p =>
    Finset.prod_one_add _
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun J _ => i1 J, integral_finsetSum _ fun J _ => i2 J, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← integral_sub (i1 J) (i2 J), ← integral_finsetSum _ fun T _ => i3 J T]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have := prod_add_sub J (fun i => δ (uOf a Y p.1 p.2 i)) (fun i => E (uOf a Y p.1 p.2 i))
  simp only [Pi.add_apply] at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun i _ => ?_
  unfold gT; split_ifs <;> rfl

theorem pert (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (δ E : ℝ → ℝ)
    (hδ : Measurable δ) (hE : Measurable E) (hbδ : ExpB δ) (hbE : ExpB E) (d : ℕ → ℝ≥0∞)
    (hd : ∀ r, n2 (Tr (ρr (Fintype.card κ) r) E) ≤ d r) :
    (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR fun u => 1 + (δ u + E u)) Y -
        FgR a (prodR fun u => 1 + δ u) Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 (Fintype.card κ), ((Fintype.card κ).choose r : ℝ≥0∞) *
        ((n2 (Tr (ρr (Fintype.card κ) r) δ) + d r) ^ r - n2 (Tr (ρr (Fintype.card κ) r) δ) ^ r) := by
  obtain ⟨K, k, hk, hK⟩ := expB_family (fun b : Bool => if b then E else δ) fun b => by
    cases b <;> simp [hbδ, hbE]
  have hKE : ∀ u, |E u| ≤ K * Real.exp (k * |u|) := fun u => by simpa using hK true u
  have hKδ : ∀ u, |δ u| ≤ K * Real.exp (k * |u|) := fun u => by simpa using hK false u
  have hgT : ∀ (T : Finset κ) (i : κ) (u : ℝ), |gT T δ E i u| ≤ K * Real.exp (k * |u|) := fun T i u => by
    unfold gT; split_ifs; exacts [hKE u, hKδ u]
  have hmT : ∀ (T : Finset κ) (i : κ), Measurable (gT T δ E i) := fun T i => by unfold gT; split_ifs; exacts [hE, hδ]
  set h := Fintype.card κ
  set N : ℕ → ℝ≥0∞ := fun r => n2 (Tr (ρr h r) δ)
  refine (lp2_le_eLpNorm _ _).trans ?_
  have e : (fun Y => FgR a (prodR fun u => 1 + (δ u + E u)) Y - FgR a (prodR fun u => 1 + δ u) Y) =
      ∑ J ∈ (Finset.univ : Finset κ).powerset, ∑ T ∈ J.powerset.erase ∅,
        fun Y => ∫ p, ∏ i ∈ J, gT T δ E i (uOf a Y p.1 p.2 i) ∂cpl ι κ := by
    funext Y
    rw [F_pert a ha δ E hδ hE hbδ hbE Y, Finset.sum_apply]
    exact Finset.sum_congr rfl fun J _ => by rw [Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  have step : ∀ J ∈ (Finset.univ : Finset κ).powerset,
      eLpNorm (∑ T ∈ J.powerset.erase ∅, fun Y => ∫ p, ∏ i ∈ J, gT T δ E i (uOf a Y p.1 p.2 i) ∂cpl ι κ) 2 (Hermite.γ ι)
        ≤ (N J.card + d J.card) ^ J.card - N J.card ^ J.card := by
    intro J _
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    have hNt : N J.card ≠ ∞ := n2_lt_top (measurable_Sg _ hδ |>.comp (measurable_const_mul _))
      (Tr_expB _ hδ hbδ)
    rw [← sum_ite_pow J (N J.card) (d J.card) hNt]
    refine Finset.sum_le_sum fun T hT => ?_
    have hT0 : T ≠ ∅ := Finset.ne_of_mem_erase hT
    have hTJ : T ⊆ J := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hT)
    have hJ : J.Nonempty := (Finset.nonempty_iff_ne_empty.2 hT0).mono hTJ
    refine (EJ_eLp a ha J hJ (gT T δ E) K k hk (hgT T) (hmT T)).trans ?_
    refine Finset.prod_le_prod' fun i _ => ?_
    unfold gT
    split_ifs
    · exact hd _
    · exact le_rfl
  refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.card_empty, pow_zero, tsub_self, add_zero]
  exact sum_nonempty_card (fun r => (N r + d r) ^ r - N r ^ r)

theorem dampE_holds : DampE := by
  intro ι κ _ _ _ _ a δ δp δm hκ ha hδ hδp hδm hbδ hbp hbm hle hm1
  have hB : ExpB fun u => δp u - δm u := by
    simpa [sub_eq_add_neg] using expB_add hbp (expB_neg hbm)
  have hBm : Measurable fun u => δp u - δm u := hδp.sub hδm
  refine ⟨damp_one a ha δ hδ hbδ, ?_, ?_⟩
  · have hd : ∀ r, n2 (Tr (ρr (Fintype.card κ) r) fun u => δp u - δ u) ≤
        n2 (Tr (ρr (Fintype.card κ) r) fun u => δp u - δm u) := fun r =>
      n2_mono fun x => (abs_Tr_le _ (E := fun u => δp u - δ u) (hδp.sub hδ) hBm hB (fun u => by
        show |δp u - δ u| ≤ δp u - δm u
        rw [abs_of_nonneg (by linarith [(hle u).2])]; linarith [(hle u).1]) x).trans (le_abs_self _)
    have := pert a ha δ (fun u => δp u - δ u) hδ (hδp.sub hδ) hbδ
      (by simpa [sub_eq_add_neg] using expB_add hbp (expB_neg hbδ)) _ hd
    simpa only [add_sub_cancel] using this
  · have hd : ∀ r, n2 (Tr (ρr (Fintype.card κ) r) fun u => δm u - δ u) ≤
        n2 (Tr (ρr (Fintype.card κ) r) fun u => δp u - δm u) := fun r =>
      n2_mono fun x => (abs_Tr_le _ (E := fun u => δm u - δ u) (hδm.sub hδ) hBm hB (fun u => by
        show |δm u - δ u| ≤ δp u - δm u
        rw [abs_of_nonpos (by linarith [(hle u).1])]; linarith [(hle u).2]) x).trans (le_abs_self _)
    have := pert a ha δ (fun u => δm u - δ u) hδ (hδm.sub hδ) hbδ
      (by simpa [sub_eq_add_neg] using expB_add hbm (expB_neg hbδ)) _ hd
    simp only [add_sub_cancel] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine lintegral_congr fun Y => ?_
    congr 1
    ring

end MomentMatching.Proof
end
