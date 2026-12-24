import Graupel.Proof.Rejection.AdDefs
import Graupel.Proof.Rejection.BlockDensBase
import Graupel.Proof.Rejection.LpMarg
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.Ad.IdealP

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]

lemma Ex_mul (S : Source Ξ ι) (c : ℝ) (f : (ι → ℝ) → ℝ) : S.Ex (fun x => c * f x) = c * S.Ex f := by
  simp only [Source.Ex, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma Ex_congr (S : Source Ξ ι) {f g : (ι → ℝ) → ℝ} (h : ∀ x, f x = g x) : S.Ex f = S.Ex g := by
  simp only [Source.Ex, h]

lemma Ex_pos (S : Source Ξ ι) {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 < f x) : 0 < S.Ex f := by
  obtain ⟨ξ, -, hξ⟩ : ∃ ξ ∈ (univ : Finset Ξ), 0 < S.w ξ := by
    by_contra hc
    push Not at hc
    have := sum_nonpos hc
    rw [S.sum_w] at this; linarith
  unfold Source.Ex
  exact sum_pos' (fun ξ' _ => mul_nonneg (S.w_nonneg ξ') (hf _).le) ⟨ξ, mem_univ _, mul_pos hξ (hf _)⟩

lemma integrable_Ex (S : Source Ξ ι) {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → (ι → ℝ) → ℝ} (h : ∀ x, Integrable (fun t => f t x) μ) :
    Integrable (fun t => S.Ex (f t)) μ := by
  unfold Source.Ex
  exact integrable_finsetSum _ fun ξ _ => (h _).const_mul _

lemma integral_Ex (S : Source Ξ ι) {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → (ι → ℝ) → ℝ} (h : ∀ x, Integrable (fun t => f t x) μ) :
    ∫ t, S.Ex (f t) ∂μ = S.Ex fun x => ∫ t, f t x ∂μ := by
  unfold Source.Ex
  rw [integral_finsetSum _ fun ξ _ => (h _).const_mul _]
  exact sum_congr rfl fun ξ _ => integral_const_mul _ _

lemma F_k1 (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) (u : ι → ℝ) :
    S.F ρ u = S.Ex fun x => ∏ a, k1 (1 - ρ ^ 2) (x a) (u a) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  have hp := (Nd_pos one_pos u).ne'
  unfold Source.F
  rw [div_eq_inv_mul, ← Ex_mul]
  refine Ex_congr S fun x => ?_
  rw [← Nd_div hφ]; field_simp

lemma measurable_F (S : Source Ξ ι) {ρ : ℝ} (hρ : ρ ^ 2 < 1) : Measurable (S.F ρ) := by
  have : S.F ρ = fun u => S.Ex fun x => ∏ a, k1 (1 - ρ ^ 2) (x a) (u a) := funext (F_k1 S hρ)
  rw [this]
  unfold Source.Ex
  exact Finset.measurable_sum _ fun ξ _ => (measurable_prod_k1 _ _ univ).const_mul _

lemma F_tilt (S : Source Ξ ι) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (v u : ι → ℝ) :
    S.F ρ (u - (ρ ^ 2)⁻¹ • v) =
      S.Ex fun x => Real.exp (logRatio (ρ ^ 2) v x) * ∏ a, k1 (1 - ρ ^ 2) ((v + x) a) (u a) := by
  have hα : 0 < ρ ^ 2 := by positivity
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  rw [F_k1 S hρ]
  refine Ex_congr S fun x => ?_
  have hL := L1 hα hφ v x u
  have hs : ρ ^ 2 + (1 - ρ ^ 2) = 1 := by ring
  have hc : (1 + (1 - ρ ^ 2) / ρ ^ 2) = (ρ ^ 2)⁻¹ := by field_simp; ring
  rw [hs, hc] at hL
  have p1 := (Nd_pos one_pos (u - (ρ ^ 2)⁻¹ • v)).ne'
  have p2 := (Nd_pos one_pos u).ne'
  rw [← Nd_div hφ x (u - (ρ ^ 2)⁻¹ • v), ← Nd_div hφ (v + x) u, ← mul_div_assoc, ← sub_sub, hL]
  field_simp

lemma tame_bound {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ y, |G y| ≤ C * Real.exp (K * ∑ i, |y i|) := by
  obtain ⟨-, C, K, h⟩ := hG
  have hC : 0 ≤ C := by
    have := h 0
    have h2 : 0 ≤ C * Real.exp (K * ∑ i, |(0 : ι → ℝ) i|) := (abs_nonneg _).trans this
    simpa using h2
  refine ⟨C, max K 0, hC, le_max_right _ _, fun y => (h y).trans ?_⟩
  have hs : 0 ≤ ∑ i, |y i| := sum_nonneg fun i _ => abs_nonneg (y i)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) hC

lemma integrable_exp_abs (c : ℝ) :
    Integrable (fun z : ι → ℝ => Real.exp (c * ∑ i, |z i|)) (gaussian ι) := by
  have e : (fun z : ι → ℝ => Real.exp (c * ∑ i, |z i|)) =
      fun z => ∏ i, (fun t => Real.exp (c * |t|)) (z i) := by
    funext z; rw [mul_sum, Real.exp_sum]
  rw [e]
  refine Integrable.fintype_prod (f := fun _ t => Real.exp (c * |t|)) fun _ => ?_
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; have := (Real.exp_pos (-c * t)).le; simp only [Pi.add_apply]; linarith
  · rw [abs_of_nonpos ht]; have := (Real.exp_pos (c * t)).le; simp only [Pi.add_apply]
    have : c * -t = -c * t := by ring
    rw [this]; linarith

lemma tame_comp {G : (ι → ℝ) → ℝ} (hG : Tame G) {T : (ι → ℝ) → (ι → ℝ)} (hT : Measurable T)
    (c0 c1 : ℝ) (_hc1 : 0 ≤ c1) (hb : ∀ z, ∑ i, |T z i| ≤ c0 + c1 * ∑ i, |z i|) :
    Integrable (fun z => G (T z)) (gaussian ι) := by
  obtain ⟨C, K, hC, hK, h⟩ := tame_bound hG
  refine ((integrable_exp_abs (K * c1)).const_mul (C * Real.exp (K * c0))).mono'
    (hG.1.comp hT).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (h (T z)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  calc K * ∑ i, |T z i| ≤ K * (c0 + c1 * ∑ i, |z i|) := by gcongr; exact hb z
    _ = K * c0 + K * c1 * ∑ i, |z i| := by ring

lemma measurable_merge (T : Finset ι) (y : ι → ℝ) : Measurable (merge T y) := by
  refine Measurable.of_eval fun a => ?_
  unfold merge
  split_ifs
  · exact measurable_pi_apply a
  · exact measurable_const

lemma sum_abs_shift (x : ι → ℝ) (s : ℝ) (z : ι → ℝ) :
    ∑ i, |(x + s • z) i| ≤ ∑ i, |x i| + |s| * ∑ i, |z i| := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (abs_add_le _ _).trans (by rw [abs_mul])

lemma tame_shift {G : (ι → ℝ) → ℝ} (hG : Tame G) (x : ι → ℝ) (s : ℝ) :
    Integrable (fun z => G (x + s • z)) (gaussian ι) :=
  tame_comp hG (by fun_prop) _ |s| (abs_nonneg s) (sum_abs_shift x s)

lemma tame_one : Tame (fun _ : ι → ℝ => (1 : ℝ)) :=
  ⟨measurable_const, 1, 0, fun y => by simp⟩

lemma map_gaussV {φ : ι → ℝ} (hφ : ∀ a, 0 < φ a) (m : ι → ℝ) :
    (gaussian ι).map (fun g a => m a + √(φ a) * g a) =
             (gaussian ι).withDensity fun z => ENNReal.ofReal (∏ a, k1 (φ a) (m a) (z a)) := by
  have h1 : (gaussian ι).map (fun g a => m a + √(φ a) * g a) =
      Measure.pi fun a => gaussian₁.map (fun g => m a + √(φ a) * g) := by
    rw [gaussian, ← Measure.pi_map_pi (fun a => by fun_prop)]
  have : ∀ a, IsProbabilityMeasure (gaussian₁.map fun g => m a + √(φ a) * g) := fun a =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  have hi : ∀ a, Integrable ((s a).indicator (k1 (φ a) (m a))) gaussian₁ := fun a =>
    (integrable_k1 (hφ a) _).indicator (hs a)
  have h0 : ∀ a z, 0 ≤ (s a).indicator (k1 (φ a) (m a)) z := fun a z =>
    Set.indicator_nonneg (fun z _ => (k1_pos (hφ a) _ z).le) z
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (∏ a, k1 (φ a) (m a) (z a))) =
      fun z => ENNReal.ofReal (∏ a, (s a).indicator (k1 (φ a) (m a)) (z a)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]; congr 1
      exact prod_congr rfl fun a _ => (Set.indicator_of_mem (hz a trivial) _).symm
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨a, ha⟩ : ∃ a, z a ∉ s a := by simpa using hz
      rw [prod_eq_zero (mem_univ a) (Set.indicator_of_notMem ha _)]; simp
  rw [e, gaussian, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (Filter.Eventually.of_forall fun z => prod_nonneg fun a _ => h0 a _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun a _ => integral_nonneg (h0 a)]
  refine prod_congr rfl fun a _ => ?_
  rw [map_gauss1 (hφ a), withDensity_apply _ (hs a), ← lintegral_indicator (hs a),
    ofReal_integral_eq_lintegral_ofReal (hi a) (Filter.Eventually.of_forall (h0 a))]
  congr 1; funext z
  by_cases hz : z ∈ s a <;> simp [hz]

lemma measurable_affV (φ m : ι → ℝ) : Measurable fun (g : ι → ℝ) (a : ι) => m a + √(φ a) * g a := by
  fun_prop

lemma intV {φ : ι → ℝ} (hφ : ∀ a, 0 < φ a) (m : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun g => f (fun a => m a + √(φ a) * g a)) (gaussian ι)) :
    Integrable (fun z => (∏ a, k1 (φ a) (m a) (z a)) * f z) (gaussian ι) ∧
      ∫ z, (∏ a, k1 (φ a) (m a) (z a)) * f z ∂(gaussian ι) =
        ∫ g, f (fun a => m a + √(φ a) * g a) ∂(gaussian ι) := by
  have hmk : Measurable fun z : ι → ℝ => ∏ a, k1 (φ a) (m a) (z a) :=
    Finset.measurable_prod _ fun a _ => (measurable_k1 _ _).comp (measurable_pi_apply a)
  have h1 : Integrable f ((gaussian ι).map fun g a => m a + √(φ a) * g a) :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_affV φ m).aemeasurable).2 hi
  rw [map_gaussV hφ, integrable_withDensity_iff_integrable_smul' hmk.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  refine ⟨h1.congr (Filter.Eventually.of_forall fun z => ?_), ?_⟩
  · simp only
    rw [ENNReal.toReal_ofReal (prod_nonneg fun a _ => (k1_pos (hφ a) _ _).le), smul_eq_mul]
  · rw [← integral_map (measurable_affV φ m).aemeasurable hf.aestronglyMeasurable, map_gaussV hφ,
      integral_withDensity_eq_integral_toReal_smul hmk.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext z
    rw [ENNReal.toReal_ofReal (prod_nonneg fun a _ => (k1_pos (hφ a) _ _).le), smul_eq_mul]

lemma k1_one_zero (t : ℝ) : k1 1 0 t = 1 := by
  unfold k1
  rw [show -(t - 0) ^ 2 / (2 * 1) + t ^ 2 / 2 = 0 by ring]
  simp

lemma prod_k1_on {φ : ℝ} (T : Finset ι) (x z : ι → ℝ) :
    ∏ a ∈ T, k1 φ (x a) (z a) =
      ∏ a, k1 (if a ∈ T then φ else 1) (if a ∈ T then x a else 0) (z a) := by
  rw [← prod_mul_prod_compl T, prod_eq_one (s := Tᶜ) fun a ha => by
      have : a ∉ T := mem_compl.1 ha
      simp only [this, if_false, k1_one_zero], mul_one]
  exact prod_congr rfl fun a ha => by simp [ha]

lemma int_on {φ : ℝ} (hφ : 0 < φ) (T : Finset ι) (x : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (hd : Reads T f) (hi : Integrable (fun g => f (x + √φ • g)) (gaussian ι)) :
    Integrable (fun z => (∏ a ∈ T, k1 φ (x a) (z a)) * f z) (gaussian ι) ∧
      ∫ z, (∏ a ∈ T, k1 φ (x a) (z a)) * f z ∂(gaussian ι) = ∫ g, f (x + √φ • g) ∂(gaussian ι) := by
  have hφ' : ∀ a, 0 < (if a ∈ T then φ else 1) := fun a => by split_ifs <;> linarith
  have e : ∀ g : ι → ℝ, f (fun a => (if a ∈ T then x a else 0) + √(if a ∈ T then φ else 1) * g a) =
      f (x + √φ • g) := fun g => hd _ _ fun a ha => by simp [ha]
  have H := intV hφ' (fun a => if a ∈ T then x a else 0) hf (by simp only [e]; exact hi)
  simp only [← prod_k1_on, e] at H
  exact H

lemma merge_merge (S T : Finset ι) (y z' z : ι → ℝ) :
    merge T (merge S y z') z = merge (S ∪ T) y (merge T z' z) := by
  funext a
  simp only [merge, mem_union]
  by_cases hT : a ∈ T <;> by_cases hS : a ∈ S <;> simp [hT, hS]

lemma mg_union (S T : Finset ι) {f : (ι → ℝ) → ℝ} (hf : Measurable f) (y : ι → ℝ)
    (hi : Integrable (fun z => f (merge (S ∪ T) y z)) (gaussian ι)) : mg (S ∪ T) f y = mg S (mg T f) y := by
  unfold mg
  simp only [merge_merge]
  have hmp := measurePreserving_merge (ι := ι) T
  have hgm : Measurable fun w => f (merge (S ∪ T) y w) := hf.comp (measurable_merge _ _)
  have hint : Integrable (fun q : (ι → ℝ) × (ι → ℝ) => f (merge (S ∪ T) y (merge T q.1 q.2)))
      ((gaussian ι).prod (gaussian ι)) := (hmp.integrable_comp hgm.aestronglyMeasurable).2 hi
  rw [← integral_prod _ hint]
  have := integral_map (μ := (gaussian ι).prod (gaussian ι)) hmp.measurable.aemeasurable
    hgm.aestronglyMeasurable
  rw [hmp.map_eq] at this
  exact this

end Mldsa.LawG.Ad.IdealP
