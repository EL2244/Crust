import Rime.Proof.Lemmas.Binding.SmPeel
import Rime.Proof.Lemmas.Hints.Round

open scoped ENNReal Classical
open Finset

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding Rime.Lemmas.Hints

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Fintype X]

theorem theta_ratio {α a b c d : ℝ} (hα : 1 ≤ α) (ha : α ≤ a) (hb : α ≤ b) (hc : α ≤ c) (hd : α ≤ d)
    (h : a * b = c * d) (x y z w : ℝ) :
    theta a x * theta b y ≤ ((1 + delta α) / (1 - delta α)) ^ 2 * (theta c z * theta d w) := by
  have h0 : 0 < α := by linarith
  have hq := one_sub_delta_pos hα
  have hp := one_add_delta_pos α
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hr : 0 < √(2 * Real.pi) := by have := Real.pi_pos; positivity
  calc theta a x * theta b y
      ≤ (a * √(2 * Real.pi) * (1 + delta α)) * (b * √(2 * Real.pi) * (1 + delta α)) :=
        mul_le_mul (theta_mem h0 ha x).2 (theta_mem h0 hb y).2 (theta_nonneg _ _) (by positivity)
    _ = (a * b) * (√(2 * Real.pi) * (1 + delta α)) ^ 2 := by ring
    _ = ((1 + delta α) / (1 - delta α)) ^ 2 *
        ((c * √(2 * Real.pi) * (1 - delta α)) * (d * √(2 * Real.pi) * (1 - delta α))) := by
        rw [h]; field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (theta_mem h0 hc z).1 (theta_mem h0 hd w).1 (by positivity) (theta_nonneg _ _)

noncomputable def cv (α : ℝ) (ι : Type) [Fintype ι] : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * r0 α (Fintype.card ι)))

theorem ofReal_prod_le {α : ℝ} (hα : 1 ≤ α) {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ ((1 + delta α) / (1 - delta α)) ^ 2 * g i) :
    ENNReal.ofReal (∏ i, f i) ≤ cv α ι * ENNReal.ofReal (∏ i, g i) := by
  rw [cv, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((prod_le_prod₀ (fun i _ => hf i) fun i _ => h i).trans_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, two_mul, Real.exp_add, exp_r0 hα, ← div_pow, ← mul_pow, sq]

theorem conv_within {α : ℝ} (hα : 1 ≤ α) {s t u : ι → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hu : ∀ i, 0 < u i) (hu2 : ∀ i, u i ^ 2 = s i ^ 2 + t i ^ 2) (h1 : ∀ i, α ≤ s i) (h2 : ∀ i, α ≤ t i)
    (h3 : ∀ i, α ≤ u i) (h4 : ∀ i, α ≤ cw s t i) (μ ν : ι → ℝ) (Z : ι → ℤ) :
    ∑' z, Dpmf s μ hs z * Dpmf t ν ht (Z - z) ≤ cv α ι * Dpmf u (μ + ν) hu Z ∧
      Dpmf u (μ + ν) hu Z ≤ cv α ι * ∑' z, Dpmf s μ hs z * Dpmf t ν ht (Z - z) := by
  rw [tsum_congr (gauss_cond_eq hs ht μ ν Z), ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, Dpmf_apply]
  have hE : ∀ i, dpm (u i) ((μ + ν) i) (Z i)
      = Real.exp (-((Z i : ℝ) - ν i - μ i) ^ 2 / (2 * (s i ^ 2 + t i ^ 2))) / theta (u i) ((μ + ν) i) := by
    intro i
    unfold dpm rho
    rw [hu2, Pi.add_apply]
    congr 4; ring
  have hw : ∀ i, cw s t i * u i = s i * t i := by
    intro i
    have := hu i
    unfold cw
    rw [← hu2, Real.sqrt_sq this.le]; field_simp
  have p1 := fun i => theta_pos (hs i) (μ i)
  have p2 := fun i => theta_pos (ht i) (ν i)
  have p3 := fun i => theta_pos (hu i) ((μ + ν) i)
  have p4 := fun i => theta_pos (cw_pos hs ht i) (cc s t μ ν Z i)
  constructor
  · refine ofReal_prod_le hα (fun i => ?_) fun i => ?_
    · have := p1 i; have := p2 i; have := p4 i; positivity
    · have k := theta_ratio hα (h4 i) (h3 i) (h1 i) (h2 i) (hw i) (cc s t μ ν Z i) ((μ + ν) i) (μ i) (ν i)
      rw [hE, ← mul_div_assoc, div_le_div_iff₀ (mul_pos (p1 i) (p2 i)) (p3 i)]
      have := mul_le_mul_of_nonneg_left k
        (Real.exp_pos (-((Z i : ℝ) - ν i - μ i) ^ 2 / (2 * (s i ^ 2 + t i ^ 2)))).le
      linarith
  · refine ofReal_prod_le hα (fun i => dpm_nonneg _ _ _) fun i => ?_
    have k := theta_ratio hα (h1 i) (h2 i) (h4 i) (h3 i) (hw i).symm (μ i) (ν i) (cc s t μ ν Z i) ((μ + ν) i)
    rw [hE, ← mul_div_assoc, div_le_div_iff₀ (p3 i) (mul_pos (p1 i) (p2 i))]
    have := mul_le_mul_of_nonneg_left k
      (Real.exp_pos (-((Z i : ℝ) - ν i - μ i) ^ 2 / (2 * (s i ^ 2 + t i ^ 2)))).le
    linarith

end Rime.Lemmas.Binding
