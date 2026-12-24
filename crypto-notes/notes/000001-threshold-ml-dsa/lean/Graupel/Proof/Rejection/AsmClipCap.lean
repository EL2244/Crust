import Graupel.Proof.Rejection.AsmClipPair
import Graupel.Proof.Rejection.AsmClipWBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG

namespace Clip

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def hs (T : ℝ) (w : ι → ℝ) : (ι → ℝ) → ℝ :=
  Set.indicator {y | T < y ⬝ᵥ w} fun _ => 1

lemma meas_hs (T : ℝ) (w : ι → ℝ) : MeasurableSet {y : ι → ℝ | T < y ⬝ᵥ w} :=
  measurableSet_lt measurable_const (cw_meas_dot w)

lemma hs_mem (T : ℝ) (w y : ι → ℝ) : 0 ≤ hs T w y ∧ hs T w y ≤ 1 := by
  unfold hs; by_cases h : T < y ⬝ᵥ w <;> simp [Set.indicator, h]

lemma measurable_hs (T : ℝ) (w : ι → ℝ) : Measurable (hs T w) :=
  measurable_const.indicator (meas_hs T w)

lemma dep_hs {S : Finset ι} {w : ι → ℝ} (hw : ∀ a, a ∉ S → w a = 0) (T : ℝ) : Reads S (hs T w) := by
  intro y y' h
  have : y ⬝ᵥ w = y' ⬝ᵥ w := sum_congr rfl fun a _ => by
    by_cases ha : a ∈ S
    · rw [h a ha]
    · rw [hw a ha, mul_zero, mul_zero]
  unfold hs; simp only [Set.indicator, Set.mem_setOf_eq, this]

lemma half_le (w : ι → ℝ) :
    1 / 2 ≤ ∫ z, Set.indicator {z : ι → ℝ | 0 ≤ z ⬝ᵥ w} (fun _ => (1 : ℝ)) z ∂(gaussian ι) := by
  set ν := gaussianReal 0 (normSq w).toNNReal
  have hm1 : Measurable (Set.indicator (Set.Ici (0 : ℝ)) fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Ici
  have e1 : ∫ z, Set.indicator {z : ι → ℝ | 0 ≤ z ⬝ᵥ w} (fun _ => (1 : ℝ)) z ∂(gaussian ι) =
      ∫ t, Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) t ∂ν := by
    rw [← integral_dot w hm1]
    congr 1
  have hneg : ν.map (fun t => -t) = ν := by rw [gaussianReal_map_neg]; simp [ν]
  have e2 : ∫ t, Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) t ∂ν =
      ∫ t, Set.indicator (Set.Iic (0 : ℝ)) (fun _ => (1 : ℝ)) t ∂ν := by
    conv_lhs => rw [← hneg]
    rw [integral_map (by fun_prop) hm1.aestronglyMeasurable]
    congr 1; funext t; by_cases h : 0 ≤ -t <;> by_cases h' : t ≤ 0 <;> simp [Set.indicator, h, h'] <;> linarith
  have i1 : Integrable (Set.indicator (Set.Ici (0 : ℝ)) fun _ => (1 : ℝ)) ν :=
    (integrable_const 1).indicator measurableSet_Ici
  have i2 : Integrable (Set.indicator (Set.Iic (0 : ℝ)) fun _ => (1 : ℝ)) ν :=
    (integrable_const 1).indicator measurableSet_Iic
  have h3 : (1 : ℝ) ≤ ∫ t, (Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) t +
      Set.indicator (Set.Iic (0 : ℝ)) (fun _ => (1 : ℝ)) t) ∂ν := by
    have i12 : Integrable (fun t => Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) t +
        Set.indicator (Set.Iic (0 : ℝ)) (fun _ => (1 : ℝ)) t) ν := i1.add i2
    calc (1 : ℝ) = ∫ t, (1 : ℝ) ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const 1) i12 fun t => ?_
    by_cases h : 0 ≤ t
    · have : Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) t = 1 := by simp [h]
      have h2 := Set.indicator_nonneg (s := Set.Iic (0 : ℝ)) (f := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) t
      simp only; linarith
    · have : Set.indicator (Set.Iic (0 : ℝ)) (fun _ => (1 : ℝ)) t = 1 := by
        simp [le_of_lt (not_le.1 h)]
      have h2 := Set.indicator_nonneg (s := Set.Ici (0 : ℝ)) (f := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) t
      simp only; linarith
  rw [integral_add i1 i2, ← e2] at h3
  rw [e1]; linarith

lemma hs_le_sm {ρ : ℝ} (T : ℝ) (w x : ι → ℝ) : hs T w x ≤ 2 * sm ρ (hs T w) x := by
  by_cases hx : T < x ⬝ᵥ w
  · have h1 : hs T w x = 1 := by simp [hs, Set.indicator, hx]
    rw [h1]
    have h2 : ∀ z : ι → ℝ, Set.indicator {z : ι → ℝ | 0 ≤ z ⬝ᵥ w} (fun _ => (1 : ℝ)) z ≤
        hs T w (x + √(1 - ρ ^ 2) • z) := by
      intro z
      by_cases hz : 0 ≤ z ⬝ᵥ w
      · have h5 : T < (x + √(1 - ρ ^ 2) • z) ⬝ᵥ w := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
          have := mul_nonneg (Real.sqrt_nonneg (1 - ρ ^ 2)) hz
          linarith
        have e : hs T w (x + √(1 - ρ ^ 2) • z) = 1 := by
          unfold hs; exact Set.indicator_of_mem (s := {y : ι → ℝ | T < y ⬝ᵥ w}) h5 _
        rw [e]
        exact Set.indicator_le_self' (fun _ _ => zero_le_one) z
      · simp only [Set.indicator, Set.mem_setOf_eq, hz, if_false]; exact (hs_mem T w _).1
    have h3 : 1 / 2 ≤ sm ρ (hs T w) x := by
      refine (half_le w).trans (integral_mono ((integrable_const 1).indicator ?_) ?_ h2)
      · exact measurableSet_le measurable_const (cw_meas_dot w)
      · exact (integrable_const 1).mono' ((measurable_hs T w).comp (by fun_prop)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (hs_mem T w _).1]; exact (hs_mem T w _).2)
    linarith
  · have h1 : hs T w x = 0 := by simp [hs, Set.indicator, hx]
    rw [h1]
    have : 0 ≤ sm ρ (hs T w) x := integral_nonneg fun z => (hs_mem T w _).1
    linarith

end Clip

end Mldsa.LawG
