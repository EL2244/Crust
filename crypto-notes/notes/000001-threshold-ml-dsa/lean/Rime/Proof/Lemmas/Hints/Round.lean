import Rime.Proof.Lemmas.Hints.RoundD

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Hints

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def I0 (α : ℝ) (m : ℕ) : Set ℝ := Set.Icc ((1 + delta α) ^ m)⁻¹ ((1 - delta α) ^ m)⁻¹

noncomputable def r0 (α : ℝ) (m : ℕ) : ℝ := m * Real.log ((1 + delta α) / (1 - delta α))

lemma one_sub_delta_pos {α : ℝ} (hα : 1 ≤ α) : 0 < 1 - delta α := by linarith [delta_lt_one hα]

lemma one_add_delta_pos (α : ℝ) : 0 < 1 + delta α := by linarith [delta_nonneg α]

lemma exp_r0 {α : ℝ} (hα : 1 ≤ α) (m : ℕ) :
    rexp (r0 α m) = (1 + delta α) ^ m / (1 - delta α) ^ m := by
  unfold r0
  rw [Real.exp_nat_mul, Real.exp_log (div_pos (one_add_delta_pos α) (one_sub_delta_pos hα)), div_pow]

theorem I0_ratio {α : ℝ} (hα : 1 ≤ α) {m : ℕ} {x y : ℝ} (hx : x ∈ I0 α m) (hy : y ∈ I0 α m) :
    x ≤ rexp (r0 α m) * y := by
  have hp := pow_pos (one_add_delta_pos α) m
  have hq := pow_pos (one_sub_delta_pos hα) m
  rw [exp_r0 hα]
  calc x ≤ ((1 - delta α) ^ m)⁻¹ := hx.2
    _ = (1 + delta α) ^ m / (1 - delta α) ^ m * ((1 + delta α) ^ m)⁻¹ := by field_simp
    _ ≤ (1 + delta α) ^ m / (1 - delta α) ^ m * y := by
        have := hy.1
        gcongr

lemma r0_nonneg {α : ℝ} (hα : 1 ≤ α) (m : ℕ) : 0 ≤ r0 α m := by
  unfold r0
  refine mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ?_)
  rw [le_div_iff₀ (one_sub_delta_pos hα)]
  linarith [delta_nonneg α]

theorem r0_mono {α : ℝ} (hα : 1 ≤ α) {m' m : ℕ} (h : m' ≤ m) : r0 α m' ≤ r0 α m := by
  have h1 := r0_nonneg hα 1
  unfold r0 at *
  have : (m' : ℝ) ≤ m := by exact_mod_cast h
  simp only [Nat.cast_one, one_mul] at h1
  exact mul_le_mul_of_nonneg_right this h1

lemma r0_le {α : ℝ} (hα : 1 ≤ α) (m : ℕ) : r0 α m ≤ m * (2 * delta α / (1 - delta α)) := by
  unfold r0
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have hq := one_sub_delta_pos hα
  have := Real.log_le_sub_one_of_pos (div_pos (one_add_delta_pos α) hq)
  have e : (1 + delta α) / (1 - delta α) - 1 = 2 * delta α / (1 - delta α) := by
    field_simp; ring
  linarith

lemma r0_le_rpow {α k : ℝ} (hα : 1 ≤ α) (hk : 20 ≤ k) (hd : delta α ≤ (2 : ℝ) ^ (-k)) :
    r0 α 2816 ≤ (2 : ℝ) ^ (-(k - 12.49)) := by
  have h20 : (2 : ℝ) ^ (-k) ≤ 1 / 10000 := by
    calc (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(20 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ (20 : ℕ))⁻¹ := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
      _ ≤ 1 / 10000 := by norm_num
  have hq := one_sub_delta_pos hα
  have h0 := delta_nonneg α
  have h1 : 2 * delta α / (1 - delta α) ≤ 2.001 * delta α := by
    rw [div_le_iff₀ hq]; nlinarith
  have h2 : (5635 : ℝ) ≤ (2 : ℝ) ^ (12.49 : ℝ) := by
    have e : (2 : ℝ) ^ (12.49 : ℝ) = (2 : ℝ) ^ (12 : ℕ) * rexp (Real.log 2 * 0.49) := by
      rw [← Real.rpow_def_of_pos (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_add (by norm_num)]
      norm_num
    have hl := Real.log_two_gt_d9
    have h3 := Real.quadratic_le_exp_of_nonneg (x := Real.log 2 * 0.49) (by positivity)
    rw [e]
    nlinarith
  have hpos : 0 < (2 : ℝ) ^ (-k) := by positivity
  calc r0 α 2816 ≤ (2816 : ℕ) * (2 * delta α / (1 - delta α)) := r0_le hα _
    _ ≤ 5635 * (2 : ℝ) ^ (-k) := by push_cast; nlinarith
    _ ≤ (2 : ℝ) ^ (12.49 : ℝ) * (2 : ℝ) ^ (-k) := by gcongr
    _ = (2 : ℝ) ^ (-(k - 12.49)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem r0_two_le : r0 2 2816 ≤ (2 : ℝ) ^ (-(100.4 : ℝ)) :=
  (r0_le_rpow (by norm_num) (by norm_num) delta_two_le).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

theorem r0_three_le : r0 3 2816 ≤ (2 : ℝ) ^ (-(242.8 : ℝ)) := by
  have h : delta 3 ≤ (2 : ℝ) ^ (-(255.29 : ℝ)) := by
    have h1 := pi_sq_gt
    have h2 := Real.log_two_lt_d9
    apply delta_le_rpow (by norm_num) <;> nlinarith
  exact (r0_le_rpow (by norm_num) (by norm_num) h).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

lemma dpm_mem {α s : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (u : ℝ) (j : ℤ) :
    (1 + delta α)⁻¹ * phi1 s (j - u) ≤ dpm s u j ∧ dpm s u j ≤ (1 - delta α)⁻¹ * phi1 s (j - u) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < s := by linarith
  have h := theta_mem hα0 hs u
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  have hc : 0 < s * √(2 * π) := by positivity
  have hr := rho_pos s (j - u)
  have ht := theta_pos hs0 u
  unfold dpm phi1
  constructor
  · calc (1 + delta α)⁻¹ * (rho s (j - u) / (s * √(2 * π)))
        = rho s (j - u) / (s * √(2 * π) * (1 + delta α)) := by field_simp
      _ ≤ rho s (j - u) / theta s u := by gcongr; exact h.2
  · calc rho s (j - u) / theta s u ≤ rho s (j - u) / (s * √(2 * π) * (1 - delta α)) := by
          gcongr; exact h.1
      _ = (1 - delta α)⁻¹ * (rho s (j - u) / (s * √(2 * π))) := by field_simp

lemma prod_dpm_mem {α : ℝ} {s : ι → ℝ} (hα : 1 ≤ α) (hs : ∀ i, α ≤ s i) (μ : ι → ℝ) (z : ι → ℤ) :
    ((1 + delta α) ^ Fintype.card ι)⁻¹ * phi s (fun i => z i - μ i) ≤ ∏ i, dpm (s i) (μ i) (z i) ∧
    ∏ i, dpm (s i) (μ i) (z i) ≤ ((1 - delta α) ^ Fintype.card ι)⁻¹ * phi s (fun i => z i - μ i) := by
  have hs0 : ∀ i, 0 < s i := fun i => by linarith [hs i]
  have hp := one_add_delta_pos α
  unfold phi
  rw [← inv_pow, ← inv_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.mpr hp).le (phi1_pos (hs0 i) _).le)
      fun i _ => (dpm_mem hα (hs i) _ _).1,
    Finset.prod_le_prod₀ (fun i _ => dpm_nonneg _ _ _) fun i _ => (dpm_mem hα (hs i) _ _).2⟩

theorem G2 {α : ℝ} {s : ι → ℝ} (hα : 1 ≤ α) (hs : ∀ i, α ≤ s i) (μ : E ι) (z : ι → ℤ) :
    (D s μ.ofLp).real {z} / phi s (intE z - μ).ofLp ∈ I0 α (Fintype.card ι) := by
  have hs0 : ∀ i, 0 < s i := fun i => by linarith [hs i]
  have h := prod_dpm_mem hα hs μ.ofLp z
  have hφ : 0 < phi s (intE z - μ).ofLp := phi_pos hs0 _
  rw [D_real_singleton]
  exact ⟨(le_div_iff₀ hφ).mpr h.1, (div_le_iff₀ hφ).mpr h.2⟩

noncomputable def convd (μ : E ι) (S : Matrix ι ι ℝ) (α : ℝ) (x : E ι) : ℝ :=
  ∫ u, phi (fun _ => α) (x - u).ofLp ∂N μ S

lemma integrable_phi_sub {α : ℝ} (hα : 0 < α) (ν : Measure (E ι)) [IsFiniteMeasure ν] (x : E ι) :
    Integrable (fun u : E ι => phi (fun _ => α) (x - u).ofLp) ν := by
  refine Integrable.of_bound (C := ∏ _i : ι, 1 / (α * √(2 * π)))
    ((continuous_phi _).comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos (fun _ => hα) _)]
  exact phi_le (fun _ => hα) _

lemma convd_pos (μ : E ι) (S : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) (x : E ι) :
    0 < convd μ S α x := by
  unfold convd
  rw [integral_pos_iff_support_of_nonneg (fun u => (phi_pos (fun _ => hα) _).le)
    (integrable_phi_sub hα _ x)]
  have : Function.support (fun u : E ι => phi (fun _ => α) (x - u).ofLp) = Set.univ :=
    Set.eq_univ_of_forall fun u => (phi_pos (fun _ => hα) _).ne'
  rw [this]; simp

theorem continuous_convd (μ : E ι) (S : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) :
    Continuous (convd μ S α) := by
  unfold convd
  refine continuous_of_dominated (bound := fun _ => ∏ _i : ι, 1 / (α * √(2 * π)))
    (fun x => ((continuous_phi _).comp (by fun_prop)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun u => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun u => (continuous_phi _).comp (by fun_prop))
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos (fun _ => hα) _)]
  exact phi_le (fun _ => hα) _

lemma N_conv (μ : E ι) {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    N μ S ∗ N 0 T = N μ (S + T) := by
  apply Measure.ext_of_charFun (E := E ι)
  ext t
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, add_mulVec, dotProduct_add]
  push_cast; ring

lemma smul_one_eq_diag (α : ℝ) : (α ^ 2 • (1 : Matrix ι ι ℝ)) = diagonal fun _ => α ^ 2 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply, diagonal]

lemma conv_withDensity_volume (ν : Measure (E ι)) [SFinite ν] {φ : E ι → ℝ≥0∞}
    (hφ : Measurable φ) :
    ν ∗ volume.withDensity φ = volume.withDensity fun x => ∫⁻ u, φ (x - u) ∂ν := by
  have hm2 : Measurable fun p : E ι × E ι => φ (p.1 - p.2) := hφ.comp measurable_sub
  have hc : Measurable fun x : E ι => ∫⁻ u, φ (x - u) ∂ν := hm2.lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_conv hg, lintegral_withDensity_eq_lintegral_mul _ hc hg]
  have h1 : ∀ u : E ι, ∫⁻ y, g (u + y) ∂(volume.withDensity φ) = ∫⁻ x, φ (x - u) * g x := by
    intro u
    rw [lintegral_withDensity_eq_lintegral_mul _ hφ (by fun_prop),
      ← lintegral_add_left_eq_self (fun x => φ (x - u) * g x) u]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply, add_sub_cancel_left]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  rfl

theorem N_add_eq_withDensity (μ : E ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {α : ℝ}
    (hα : 0 < α) :
    N μ (S + α ^ 2 • 1) = volume.withDensity fun x => ENNReal.ofReal (convd μ S α x) := by
  rw [smul_one_eq_diag, ← N_conv μ hS (posSemidef_diag_sq fun _ => α),
    N_diag_eq_withDensity (s := fun _ => α) 0 fun _ => hα]
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi (fun _ => α) (x - 0).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  rw [conv_withDensity_volume _ hm]
  congr 1
  funext x
  unfold convd
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_phi_sub hα _ x)
    (Filter.Eventually.of_forall fun u => (phi_pos (fun _ => hα) _).le)]
  simp only [sub_zero]

theorem convd_unique (μ : E ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α)
    {f : E ι → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hd : N μ (S + α ^ 2 • 1) = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    f = convd μ S α := by
  have hc := continuous_convd μ S hα
  rw [N_add_eq_withDensity μ hS hα] at hd
  have hd := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hf.measurable).aemeasurable).mp hd
  refine (Continuous.ae_eq_iff_eq volume hf hc).mp ?_
  filter_upwards [hd] with x hx
  exact ((ENNReal.ofReal_eq_ofReal_iff (convd_pos μ S hα x).le (hf0 x)).mp hx).symm

lemma RR_comp_real {α : ℝ} (hα : 0 < α) (ν : Measure (E ι)) [IsProbabilityMeasure ν] (z : ι → ℤ) :
    Integrable (fun u : E ι => ∏ i, dpm α (u i) (z i)) ν ∧
    (RR α ∘ₘ ν).real {z} = ∫ u, ∏ i, dpm α (u i) (z i) ∂ν := by
  have := isMarkovKernel_RR (ι := ι) hα
  have hm : Measurable fun u : E ι => ∏ i, dpm α (u i) (z i) :=
    Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (by fun_prop)
  have h0 : ∀ u : E ι, 0 ≤ ∏ i, dpm α (u i) (z i) :=
    fun u => Finset.prod_nonneg fun i _ => dpm_nonneg _ _ _
  have hi : Integrable (fun u : E ι => ∏ i, dpm α (u i) (z i)) ν := by
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u), ← D_real_singleton (fun _ => α) u.ofLp z,
      ← RR_apply]
    exact measureReal_le_one
  refine ⟨hi, ?_⟩
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton z) (RR α).aemeasurable]
  simp only [RR_apply, D_singleton]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

theorem G1_conv {α : ℝ} (hα : 1 ≤ α) (μ : E ι) (S : Matrix ι ι ℝ) (z : ι → ℤ) :
    (RR α ∘ₘ N μ S).real {z} / convd μ S α (intE z) ∈ I0 α (Fintype.card ι) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hi, he⟩ := RR_comp_real hα0 (N μ S) z
  have hc := convd_pos μ S hα0 (intE z)
  have hφ := integrable_phi_sub hα0 (N μ S) (intE z)
  have h := fun u : E ι => prod_dpm_mem (s := fun _ : ι => α) hα (fun _ => le_rfl) u.ofLp z
  rw [he]
  refine ⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr ?_⟩
  · unfold convd
    rw [← integral_const_mul]
    exact integral_mono (hφ.const_mul _) hi fun u => (h u).1
  · unfold convd
    rw [← integral_const_mul]
    exact integral_mono hi (hφ.const_mul _) fun u => (h u).2

theorem G1 {α : ℝ} (hα : 1 ≤ α) (μ : E ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {f : E ι → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hd : N μ (S + α ^ 2 • 1) = volume.withDensity fun x => ENNReal.ofReal (f x)) (z : ι → ℤ) :
    (RR α ∘ₘ N μ S).real {z} / f (intE z) ∈ I0 α (Fintype.card ι) := by
  rw [convd_unique μ hS (by linarith) hf hf0 hd]
  exact G1_conv hα μ S z

noncomputable def Dz (sg : ι → ℝ) : Kernel (E ι) (ι → ℤ) where
  toFun μ := D sg μ.ofLp
  measurable' := (measurable_D _).comp (by fun_prop)

lemma Dz_apply (sg : ι → ℝ) (μ : E ι) : Dz sg μ = D sg μ.ofLp := rfl

lemma isMarkovKernel_Dz {sg : ι → ℝ} (hs : ∀ i, 0 < sg i) : IsMarkovKernel (Dz sg) :=
  ⟨fun μ => isProbabilityMeasure_D hs μ.ofLp⟩

lemma le_smul_of_singleton {X : Type} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ z, P.real {z} ≤ c * Q.real {z}) : P ≤ ENNReal.ofReal c • Q := by
  refine Measure.le_iff.mpr fun t ht => ?_
  rw [← Measure.tsum_indicator_apply_singleton P t ht,
    ← Measure.tsum_indicator_apply_singleton (ENNReal.ofReal c • Q) t ht]
  refine ENNReal.tsum_le_tsum fun z => Set.indicator_le_indicator ?_
  rw [Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h z)

lemma posSemidef_diag_sub {α : ℝ} {sg : ι → ℝ} (hα : 0 ≤ α) (hs : ∀ i, α ≤ sg i) :
    (diagonal fun i => sg i ^ 2 - α ^ 2).PosSemidef :=
  PosSemidef.diagonal fun i => by
    have := hs i
    change 0 ≤ sg i ^ 2 - α ^ 2
    nlinarith

theorem step1 {α : ℝ} {sg : ι → ℝ} (hα : 1 ≤ α) (hs : ∀ i, α ≤ sg i) (μ : E ι) :
    Dz sg μ ≤ ENNReal.ofReal (rexp (r0 α (Fintype.card ι))) •
        (RR α ∘ₘ N μ (diagonal fun i => sg i ^ 2 - α ^ 2)) ∧
      RR α ∘ₘ N μ (diagonal fun i => sg i ^ 2 - α ^ 2) ≤
        ENNReal.ofReal (rexp (r0 α (Fintype.card ι))) • Dz sg μ := by
  have hs0 : ∀ i, 0 < sg i := fun i => by linarith [hs i]
  have := isMarkovKernel_RR (ι := ι) (α := α) (by linarith)
  have := isMarkovKernel_Dz hs0
  have hS := posSemidef_diag_sub (by linarith : 0 ≤ α) hs
  have hsum : (diagonal fun i => sg i ^ 2 - α ^ 2) + α ^ 2 • (1 : Matrix ι ι ℝ)
      = diagonal fun i => sg i ^ 2 := by
    rw [smul_one_eq_diag, diagonal_add]; simp
  have h1 := fun z => G1 hα μ hS (f := fun x => phi sg (x - μ).ofLp)
    ((continuous_phi _).comp (by fun_prop)) (fun x => (phi_pos hs0 _).le)
    (by rw [hsum]; exact N_diag_eq_withDensity μ hs0) z
  have h2 := fun z => G2 hα hs μ z
  have hφ : ∀ z : ι → ℤ, 0 < phi sg (intE z - μ).ofLp := fun z => phi_pos hs0 _
  constructor
  · refine le_smul_of_singleton (Real.exp_pos _).le fun z => ?_
    have := I0_ratio hα (h2 z) (h1 z)
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (hφ z)] at this
    exact this
  · refine le_smul_of_singleton (Real.exp_pos _).le fun z => ?_
    have := I0_ratio hα (h1 z) (h2 z)
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (hφ z)] at this
    exact this

end Rime.Lemmas.Hints
