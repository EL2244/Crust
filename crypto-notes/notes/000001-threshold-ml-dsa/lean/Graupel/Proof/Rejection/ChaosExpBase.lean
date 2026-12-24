import Graupel.Proof.Rejection.ChaosSpec
import Graupel.Proof.Rejection.LpShift
import Graupel.Proof.Rejection.LpTensor
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG

namespace ChaosExp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma He_zero (x : ℝ) : He' 0 x = 1 := by simp [He']

lemma h_zero (x : ℝ) : h' 0 x = 1 := by simp [h', He_zero]

lemma Hm_zero (x : ι → ℝ) : Hm (0 : ι → ℕ) x = 1 := by simp [Hm, h_zero]

lemma memLp_Hm (m : ι → ℕ) : MemLp (Hm m) 2 (gaussian ι) := allMom_Hm m 2 ENNReal.ofNat_ne_top

lemma integral_Hm_mul (m m' : ι → ℕ) :
    ∫ x, Hm m x * Hm m' x ∂(gaussian ι) = if m = m' then 1 else 0 := by
  have ho : ∀ j k : ℕ, ∫ x, h' j x * h' k x ∂gaussian₁ = if j = k then 1 else 0 := herm_ortho
  have e : ∀ x : ι → ℝ, Hm m x * Hm m' x = ∏ i, (h' (m i) (x i) * h' (m' i) (x i)) := fun x => by
    simp only [Hm, Finset.prod_mul_distrib]
  simp_rw [e]
  rw [gaussian, integral_fintype_prod_eq_prod (f := fun i t => h' (m i) t * h' (m' i) t)]
  simp_rw [ho]
  split_ifs with hmm
  · subst hmm; simp
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ m' i := by
      by_contra hc; push_neg at hc; exact hmm (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma integral_prod_mul_Hm (f : ℝ → ℝ) (m : ι → ℕ) :
    ∫ x, (∏ i, f (x i)) * Hm m x ∂(gaussian ι) = ∏ i, ∫ t, f t * h' (m i) t ∂gaussian₁ := by
  have e : ∀ x : ι → ℝ, (∏ i, f (x i)) * Hm m x = ∏ i, (f (x i) * h' (m i) (x i)) := fun x => by
    simp only [Hm, Finset.prod_mul_distrib]
  simp_rw [e]
  rw [gaussian, integral_fintype_prod_eq_prod (f := fun i t => f t * h' (m i) t)]

lemma integral_prod_sq (f : ℝ → ℝ) :
    ∫ x, (∏ i, f (x i)) ^ 2 ∂(gaussian ι) = (∫ t, f t ^ 2 ∂gaussian₁) ^ Fintype.card ι := by
  simp_rw [← Finset.prod_pow]
  rw [gaussian, integral_fintype_prod_eq_prod (f := fun _ t => f t ^ 2), Finset.prod_const,
    Finset.card_univ]

lemma measurable_prodf {f : ℝ → ℝ} (hm : Measurable f) :
    Measurable (fun x : ι → ℝ => ∏ i, f (x i)) :=
  measurable_prod_coord (f := fun _ => f) fun _ => hm

lemma memLp_prodf {f : ℝ → ℝ} (hm : Measurable f) (hf : MemLp f 2 gaussian₁) :
    MemLp (fun x : ι → ℝ => ∏ i, f (x i)) 2 (gaussian ι) := by
  rw [memLp_two_iff_integrable_sq (measurable_prodf hm).aestronglyMeasurable]
  simp_rw [← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun _ t => f t ^ 2) fun _ => hf.integrable_sq

lemma integral_sub_sum_sq {Φ : (ι → ℝ) → ℝ} (hΦ : MemLp Φ 2 (gaussian ι)) (a : (ι → ℕ) → ℝ)
    (ha : ∀ m, ∫ x, Φ x * Hm m x ∂(gaussian ι) = a m) (s : Finset (ι → ℕ)) :
    ∫ x, (Φ x - ∑ m ∈ s, a m * Hm m x) ^ 2 ∂(gaussian ι) = ∫ x, Φ x ^ 2 ∂(gaussian ι) - ∑ m ∈ s, a m ^ 2 := by
  have hH := memLp_Hm (ι := ι)
  have hQ : MemLp (fun x => ∑ m ∈ s, a m * Hm m x) 2 (gaussian ι) :=
    memLp_finsetSum s fun m _ => (hH m).const_mul (a m)
  have i1 : Integrable (fun x => Φ x ^ 2) (gaussian ι) := hΦ.integrable_sq
  have i2 : Integrable (fun x => Φ x * ∑ m ∈ s, a m * Hm m x) (gaussian ι) := hΦ.integrable_mul hQ
  have i3 : Integrable (fun x => (∑ m ∈ s, a m * Hm m x) ^ 2) (gaussian ι) := hQ.integrable_sq
  have e1 : ∫ x, Φ x * ∑ m ∈ s, a m * Hm m x ∂(gaussian ι) = ∑ m ∈ s, a m ^ 2 := by
    have : ∀ x, Φ x * ∑ m ∈ s, a m * Hm m x = ∑ m ∈ s, a m * (Φ x * Hm m x) := fun x => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [this]
    have hi : ∀ m ∈ s, Integrable (fun x => a m * (Φ x * Hm m x)) (gaussian ι) :=
      fun m _ => (hΦ.integrable_mul (hH m)).const_mul (a m)
    rw [integral_finsetSum s hi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, ha, sq]
  have e2 : ∫ x, (∑ m ∈ s, a m * Hm m x) ^ 2 ∂(gaussian ι) = ∑ m ∈ s, a m ^ 2 := by
    have : ∀ x, (∑ m ∈ s, a m * Hm m x) ^ 2 =
        ∑ m ∈ s, ∑ m' ∈ s, (a m * a m') * (Hm m x * Hm m' x) := fun x => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
    simp_rw [this]
    have hi : ∀ m ∈ s, ∀ m' ∈ s, Integrable (fun x => a m * a m' * (Hm m x * Hm m' x)) (gaussian ι) :=
      fun m _ m' _ => ((hH m).integrable_mul (hH m')).const_mul _
    have hi2 : ∀ m ∈ s, Integrable (fun x => ∑ m' ∈ s, a m * a m' * (Hm m x * Hm m' x)) (gaussian ι) :=
      fun m hm => integrable_finsetSum s (hi m hm)
    rw [integral_finsetSum s hi2]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum s (hi m hm)]
    simp_rw [integral_const_mul, integral_Hm_mul]
    simp [Finset.sum_ite_eq, hm, sq]
  have e3 : ∀ x, (Φ x - ∑ m ∈ s, a m * Hm m x) ^ 2 =
      Φ x ^ 2 - 2 * (Φ x * ∑ m ∈ s, a m * Hm m x) + (∑ m ∈ s, a m * Hm m x) ^ 2 := fun x => by
    ring
  simp_rw [e3]
  have i4 : Integrable (fun x => 2 * (Φ x * ∑ m ∈ s, a m * Hm m x)) (gaussian ι) := i2.const_mul 2
  have i5 : Integrable (fun x => Φ x ^ 2 - 2 * (Φ x * ∑ m ∈ s, a m * Hm m x)) (gaussian ι) := i1.sub i4
  rw [integral_add i5 i3, integral_sub i1 i4, integral_const_mul, e1, e2]
  ring

lemma prod_c_eq (c : ℕ → ℝ) (hc : c 0 = 1) (m : ι → ℕ) :
    ∏ i, c (m i) = ∑ S ∈ (univ : Finset ι).powerset,
      (∏ i ∈ S, (if m i = 0 then 0 else c (m i))) * (if ∀ i ∉ S, m i = 0 then 1 else 0) := by
  have e : ∀ i, c (m i) = (if m i = 0 then 0 else c (m i)) + (if m i = 0 then 1 else 0) :=
    fun i => by split_ifs with h <;> simp [h, hc]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  by_cases hS : ∀ i ∉ S, m i = 0
  · rw [if_pos hS]
    exact Finset.prod_eq_one fun i hi => by
      have : i ∉ S := (Finset.mem_sdiff.1 hi).2
      simp [hS i this]
  · rw [if_neg hS]
    push_neg at hS
    obtain ⟨i, hi, hm⟩ := hS
    exact Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩) (by simp [hm])

lemma filter_piAntidiag (S : Finset ι) (K : ℕ) :
    (piAntidiag (univ : Finset ι) K).filter (fun m => ∀ i ∉ S, m i = 0) = piAntidiag S K := by
  ext m
  simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨hs, hz⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← hs]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hz i hi
    · by_contra h; exact hi (hz i h)
  · rintro ⟨hs, hz⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← hs]
      exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        by_contra h; exact hi (hz i h)).symm
    · by_contra h; exact hi (hz i h)

lemma sum_powerset_chaos (c : ℕ → ℝ) (hc : c 0 = 1) (K : ℕ) (x : ι → ℝ) :
    ∑ S ∈ (univ : Finset ι).powerset, chaos S K (dS (fun k => if k = 0 then 0 else c k) S) x =
      ∑ m ∈ piAntidiag (univ : Finset ι) K, (∏ i, c (m i)) * Hm m x := by
  simp_rw [prod_c_eq c hc, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold chaos
  rw [← filter_piAntidiag S K, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold dS
  split_ifs <;> simp

lemma sum_Icc_one (f : ℕ → ℝ) (n : ℕ) : ∑ r ∈ Icc 1 n, f r = ∑ r ∈ range n, f (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_powerset_eq (q : Finset ι → ℝ) :
    ∑ S ∈ (univ : Finset ι).powerset, q S =
      ∑ r ∈ range (Fintype.card ι + 1), ∑ S ∈ powersetCard r (univ : Finset ι), q S := by
  have h : ∀ S ∈ (univ : Finset ι).powerset, S.card ∈ range (Fintype.card ι + 1) := fun S hS => by
    rw [mem_range, Nat.lt_succ_iff, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.mem_powerset.1 hS)
  rw [← Finset.sum_fiberwise_of_maps_to h q]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.powersetCard_eq_filter]

noncomputable def gK (d : ℕ → ℝ) (K : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 (Fintype.card ι), ∑ S ∈ powersetCard r (univ : Finset ι), chaos S K (dS d S) x

lemma one_add_gK (c : ℕ → ℝ) (hc : c 0 = 1) (K : ℕ) (x : ι → ℝ) :
    (if K = 0 then 1 else 0) + gK (fun k => if k = 0 then 0 else c k) K x =
      ∑ m ∈ piAntidiag (univ : Finset ι) K, (∏ i, c (m i)) * Hm m x := by
  rw [← sum_powerset_chaos c hc K x, sum_powerset_eq, Finset.sum_range_succ', gK, sum_Icc_one]
  have h0 : ∑ S ∈ powersetCard 0 (univ : Finset ι),
      chaos S K (dS (fun k => if k = 0 then 0 else c k) S) x = if K = 0 then 1 else 0 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    unfold chaos
    by_cases hK : K = 0
    · subst hK; simp [dS, Hm_zero]
    · simp [hK]
  rw [h0]
  ring

lemma memLp_chaos (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : MemLp (chaos S K a) 2 (gaussian ι) := by
  have : chaos S K a = fun x => ∑ m ∈ piAntidiag S K, a m * Hm m x := rfl
  rw [this]
  exact memLp_finsetSum _ fun m _ => (memLp_Hm m).const_mul (a m)

lemma memLp_gK (d : ℕ → ℝ) (K : ℕ) : MemLp (gK (ι := ι) d K) 2 (gaussian ι) := by
  have : gK (ι := ι) d K =
      fun x => ∑ r ∈ Icc 1 (Fintype.card ι), ∑ S ∈ powersetCard r (univ : Finset ι),
        chaos S K (dS d S) x := rfl
  rw [this]
  exact memLp_finsetSum _ fun r _ => memLp_finsetSum _ fun S _ => memLp_chaos S K _

lemma Pi_rot_sub (U : Matrix ι ι ℝ) (A B : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    Pi (rot U fun x => A x - B x) y = Pi (rot U A) y - Pi (rot U B) y := by
  simp only [Pi, Graupel.Rejection.Abstract.average, rot, Finset.sum_sub_distrib, sub_div]

lemma Pi_rot_sum {κ : Type} (s : Finset κ) (U : Matrix ι ι ℝ) (A : κ → (ι → ℝ) → ℝ)
    (y : ι → ℝ) : Pi (rot U fun x => ∑ k ∈ s, A k x) y = ∑ k ∈ s, Pi (rot U (A k)) y := by
  simp only [Pi, Graupel.Rejection.Abstract.average, rot]
  rw [Finset.sum_comm, Finset.sum_div]

lemma Pi_rot_const (U : Matrix ι ι ℝ) (c : ℝ) (y : ι → ℝ) : Pi (rot U fun _ => c) y = c := by
  simp only [Pi, Graupel.Rejection.Abstract.average, rot, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

lemma GK_eq (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) :
    GK d U K y = Pi (rot U (gK d K)) y := by
  unfold GK gK
  rw [Pi_rot_sum]
  rfl

lemma ae_shift {P : (ι → ℝ) → Prop} (h : ∀ᵐ y ∂(gaussian ι), P y) (v : ι → ℝ) :
    ∀ᵐ y ∂(gaussian ι), P (y - v) := by
  have hm : Measurable (fun y : ι → ℝ => y + (-v)) := by fun_prop
  have h1 : ∀ᵐ y ∂((gaussian ι).map (fun z => z + (-v))), P y := by
    rw [← LpShift.density (-v)]
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  have := ae_of_ae_map hm.aemeasurable h1
  simpa [sub_eq_add_neg] using this

lemma fatou_sq {α : Type} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℝ} {G : α → ℝ} {T : ℝ}
    (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (hint : ∀ n, Integrable (fun x => g n x ^ 2) μ) (hb : ∀ n, ∫ x, g n x ^ 2 ∂μ ≤ T ^ 2) :
    MemLp G 2 μ ∧ ∫ x, G x ^ 2 ∂μ ≤ T ^ 2 := by
  have hG : AEStronglyMeasurable G μ := aestronglyMeasurable_of_tendsto_ae atTop hg hlim
  have hl : ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ ≤ ENNReal.ofReal (T ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x ^ 2)) atTop ∂μ := by
          refine lintegral_congr_ae (hlim.mono fun x hx => ?_)
          have : Tendsto (fun n => ENNReal.ofReal (g n x ^ 2)) atTop
              (𝓝 (ENNReal.ofReal (G x ^ 2))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)
          exact this.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun n => ((hg n).aemeasurable.pow_const 2).ennreal_ofReal
      _ ≤ ENNReal.ofReal (T ^ 2) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
            (ae_of_all _ fun x => sq_nonneg (g n x))]
          exact ENNReal.ofReal_le_ofReal (hb n)
  have hsq : Integrable (fun x => G x ^ 2) μ := by
    refine ⟨(hG.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg (G x))]
    exact lt_of_le_of_lt hl ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hG).2 hsq, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (G x))
    (hG.aemeasurable.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg T) hl

lemma nrm_two {α : Type} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) :
    nrm μ 2 g = √(∫ x, g x ^ 2 ∂μ) := by
  have := nrm_even (μ := μ) (n := 2) even_two g
  rw [Real.sqrt_eq_rpow]
  simpa using this

lemma sqrt_add_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ x, (f x + g x) ^ 2 ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ) := by
  have := nrm_add_le (μ := μ) (p := 2) (by norm_num) (by simpa using hf) (by simpa using hg)
  simpa [nrm_two] using this

lemma sqrt_sum_le {α : Type} [MeasurableSpace α] {μ : Measure α} {κ : Type} (s : Finset κ)
    {F : κ → α → ℝ} (hF : ∀ k ∈ s, MemLp (F k) 2 μ) :
    √(∫ x, (∑ k ∈ s, F k x) ^ 2 ∂μ) ≤ ∑ k ∈ s, √(∫ x, F k x ^ 2 ∂μ) := by
  have := nrm_sum_le (μ := μ) (p := 2) (by norm_num) s (F := F) fun k hk => by simpa using hF k hk
  simpa [nrm_two] using this

lemma eLpNorm_two_eq {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) : eLpNorm g 2 μ = ENNReal.ofReal (√(∫ x, g x ^ 2 ∂μ)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, one_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [sq_abs]

end ChaosExp

end Mldsa.LawG
