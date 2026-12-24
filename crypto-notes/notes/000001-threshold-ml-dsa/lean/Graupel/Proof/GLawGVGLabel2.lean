import Graupel.Proof.GLawGVGLabel1
import Graupel.Proof.GLawGVGSpec
import Graupel.Proof.Rejection.Defs
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Complex

namespace Mldsa.LawG.VG.VglabelP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def th (t : ℕ) (f : ℤ) : ℝ := 2 * Real.pi * f / t

lemma th_cast (t : ℕ) (f : ℤ) (y : ℝ) :
    I * (2 * (Real.pi : ℂ) * (f : ℂ) / (t : ℂ) * (y : ℂ)) = I * ((th t f : ℂ) * (y : ℂ)) := by
  simp [th]

lemma eval_eq {K : ℕ} (t : ℕ) (Z : Band K) (dmp : Fin K → ℂ) (y : ℝ) :
    Z.eval t dmp y = ∑ k, (Z.coeff k * dmp k * cexp (I * ((th t (Z.freq k) : ℂ) * (y : ℂ)))).re := by
  unfold Band.eval
  refine sum_congr rfl fun k _ => ?_
  rw [th_cast]

lemma Lstat_add (ρ nat eps r c : ℝ) (v x z : ι → ℝ) :
    Lstat ρ nat eps r v (x + c • z) =
      Lstat ρ nat eps r v x + (-(nat * (1 + eps) / ρ ^ 2)) * c * (z ⬝ᵥ v) := by
  unfold Lstat logRatio
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

lemma Lstat_zero_add (ρ nat eps r : ℝ) (v y : ι → ℝ) :
    Lstat ρ nat eps r v y = Lstat ρ nat eps r v 0 + (-(nat * (1 + eps) / ρ ^ 2)) * (y ⬝ᵥ v) := by
  have := Lstat_add ρ nat eps r 1 v 0 y
  simpa using this

lemma Lstat_zero (ρ nat eps r : ℝ) (v : ι → ℝ) :
    Lstat ρ nat eps r v 0 = nat * (-(Abstract.normSq v / (2 * ρ ^ 2)) - r) := by
  unfold Lstat logRatio
  simp

lemma cont_cexp_dot (a : ℂ) (b : ℝ) (v : ι → ℝ) :
    Continuous fun z : ι → ℝ => a * cexp (I * ((b : ℂ) * ((z ⬝ᵥ v : ℝ) : ℂ))) := by
  unfold dotProduct
  fun_prop

lemma integrable_cexp_dot (a : ℂ) (b : ℝ) (v : ι → ℝ) :
    Integrable (fun z : ι → ℝ => a * cexp (I * ((b : ℂ) * ((z ⬝ᵥ v : ℝ) : ℂ)))) (gaussian ι) := by
  refine Integrable.mono' (integrable_const ‖a‖) (cont_cexp_dot a b v).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  have : ‖cexp (I * ((b : ℂ) * ((z ⬝ᵥ v : ℝ) : ℂ)))‖ = 1 := by
    rw [show I * ((b : ℂ) * ((z ⬝ᵥ v : ℝ) : ℂ)) = ((b * (z ⬝ᵥ v) : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [this, mul_one]

lemma integral_term (a : ℂ) (θ : ℝ) (w0 : ℝ) (β : ℝ) (v : ι → ℝ) :
    ∫ z, (a * cexp (I * ((θ : ℂ) * ((w0 + β * (z ⬝ᵥ v) : ℝ) : ℂ)))).re ∂gaussian ι =
      (a * cexp (I * ((θ : ℂ) * (w0 : ℂ))) * (Real.exp (-((θ * β) ^ 2 * Abstract.normSq v / 2)) : ℂ)).re := by
  have e : (fun z : ι → ℝ => (a * cexp (I * ((θ : ℂ) * ((w0 + β * (z ⬝ᵥ v) : ℝ) : ℂ)))).re) =
      fun z => RCLike.re ((a * cexp (I * ((θ : ℂ) * (w0 : ℂ)))) *
        cexp (I * (((θ * β : ℝ) : ℂ) * ((z ⬝ᵥ v : ℝ) : ℂ)))) := by
    funext z
    rw [RCLike.re_to_complex, mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [e, integral_re (integrable_cexp_dot _ _ v), integral_const_mul, integral_cexp_dot,
    RCLike.re_to_complex]

theorem sm_eval_dec {K : ℕ} (t : ℕ) (Z : Band K) {ρ : ℝ} (nat eps r : ℝ) (v : ι → ℝ) (l : ℝ)
    (x : ι → ℝ) (hρ1 : ρ ^ 2 ≤ 1) :
    smooth ρ (fun y => Z.eval t (fun k => dec t (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v /
            ρ ^ 4)) (l - Lstat ρ nat eps r v y)) x =
          Z.eval t (fun _ => 1) (l - Lstat ρ nat eps r v x) := by
  unfold smooth
  simp only [eval_eq]
  rw [integral_finset_sum]
  · refine sum_congr rfl fun k _ => ?_
    have e1 : ∀ z : ι → ℝ, l - Lstat ρ nat eps r v (x + √(1 - ρ ^ 2) • z) =
        (l - Lstat ρ nat eps r v x) + (nat * (1 + eps) / ρ ^ 2 * √(1 - ρ ^ 2)) * (z ⬝ᵥ v) := by
      intro z; rw [Lstat_add]; ring
    simp only [e1]
    rw [integral_term]
    congr 1
    have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
    have hE : Real.exp ((2 * Real.pi * (Z.freq k : ℝ) / t) ^ 2 * ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 *
        Abstract.normSq v / ρ ^ 4) / 2) * Real.exp (-((th t (Z.freq k) * (nat * (1 + eps) / ρ ^ 2 * √(1 - ρ ^ 2))) ^ 2 *
        Abstract.normSq v / 2)) = 1 := by
      rw [← Real.exp_add, th]
      rw [show (2 * Real.pi * (Z.freq k : ℝ) / t) ^ 2 * ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v /
          ρ ^ 4) / 2 + -((2 * Real.pi * (Z.freq k : ℝ) / t * (nat * (1 + eps) / ρ ^ 2 * √(1 - ρ ^ 2))) ^ 2 *
          Abstract.normSq v / 2) = (2 * Real.pi * (Z.freq k : ℝ) / t) ^ 2 * (nat * (1 + eps) / ρ ^ 2) ^ 2 * Abstract.normSq v / 2 *
          ((1 - ρ ^ 2) - √(1 - ρ ^ 2) ^ 2) by ring]
      rw [hs, sub_self, mul_zero, Real.exp_zero]
    have hdec : dec t (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v / ρ ^ 4) *
        ((Real.exp (-((th t (Z.freq k) * (nat * (1 + eps) / ρ ^ 2 * √(1 - ρ ^ 2))) ^ 2 * Abstract.normSq v / 2)) : ℝ) : ℂ) =
        1 := by
      unfold dec; rw [← ofReal_mul, hE, ofReal_one]
    linear_combination (Z.coeff k * cexp (I * ((th t (Z.freq k) : ℂ) * ((l - Lstat ρ nat eps r v x : ℝ) : ℂ)))) *
      hdec
  · intro k _
    have := (integrable_cexp_dot (Z.coeff k * dec t (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 *
      Abstract.normSq v / ρ ^ 4) * cexp (I * ((th t (Z.freq k) : ℂ) * ((l - Lstat ρ nat eps r v x : ℝ) : ℂ))))
      (th t (Z.freq k) * (nat * (1 + eps) / ρ ^ 2 * √(1 - ρ ^ 2))) v).re
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [RCLike.re_to_complex]
    rw [Lstat_add]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem integral_eval_dec {K : ℕ} (t : ℕ) (Z : Band K) {ρ : ℝ} (nat eps r : ℝ) (v : ι → ℝ) (l : ℝ)
    (hρ0 : ρ ≠ 0) :
    ∫ y, Z.eval t (fun k => dec t (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v / ρ ^ 4))
        (l - Lstat ρ nat eps r v y) ∂gaussian ι =
      Z.eval t (fun k => cexp (-(I * (2 * Real.pi * Z.freq k / t * (Lstat ρ nat eps r v 0 : ℂ)))) *
        (Real.exp (-((2 * Real.pi * Z.freq k / t) ^ 2 * (nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v / ρ ^ 2) / 2)) : ℂ))
        l := by
  simp only [eval_eq]
  rw [integral_finset_sum]
  · refine sum_congr rfl fun k _ => ?_
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = Lstat ρ nat eps r v 0 := ⟨_, rfl⟩
    have e1 : ∀ y : ι → ℝ, l - Lstat ρ nat eps r v y =
        (l - μ) + (nat * (1 + eps) / ρ ^ 2) * (y ⬝ᵥ v) := by
      intro y; rw [Lstat_zero_add ρ nat eps r v y, ← hμ]; ring
    simp only [e1]
    rw [integral_term, ← hμ]
    congr 1
    simp only [dec, th]
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0
    have : Real.exp ((2 * Real.pi * (Z.freq k : ℝ) / t) ^ 2 * ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v /
        ρ ^ 4) / 2) * Real.exp (-((2 * Real.pi * (Z.freq k : ℝ) / t * (nat * (1 + eps) / ρ ^ 2)) ^ 2 *
        Abstract.normSq v / 2)) = Real.exp (-((2 * Real.pi * Z.freq k / t) ^ 2 * (nat ^ 2 * (1 + eps) ^ 2 * Abstract.normSq v / ρ ^ 2) / 2)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [show (↑(l - μ) : ℂ) = (l : ℂ) + -((μ : ℝ) : ℂ) by push_cast; ring,
      mul_add, mul_add, Complex.exp_add]
    rw [← this, ofReal_mul]
    have hmu : cexp (I * (((2 * Real.pi * (Z.freq k : ℝ) / t : ℝ) : ℂ) * -((μ : ℝ) : ℂ))) =
        cexp (-(I * (2 * (Real.pi : ℂ) * (Z.freq k : ℂ) / (t : ℂ) * (μ : ℂ)))) := by
      congr 1; push_cast; ring
    rw [hmu]
    ring
  · intro k _
    have := (integrable_cexp_dot (Z.coeff k * dec t (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 *
      Abstract.normSq v / ρ ^ 4) * cexp (I * ((th t (Z.freq k) : ℂ) * ((l - Lstat ρ nat eps r v 0 : ℝ) : ℂ))))
      (th t (Z.freq k) * (nat * (1 + eps) / ρ ^ 2)) v).re
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [RCLike.re_to_complex]
    rw [Lstat_zero_add ρ nat eps r v y]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem abs_eval_le {K : ℕ} (t : ℕ) (Z : Band K) (dmp : Fin K → ℂ) (y : ℝ) :
    |Z.eval t dmp y| ≤ ∑ k, ‖Z.coeff k‖ * ‖dmp k‖ := by
  rw [eval_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul]
  have : ‖cexp (I * ((th t (Z.freq k) : ℂ) * (y : ℂ)))‖ = 1 := by
    rw [show I * ((th t (Z.freq k) : ℂ) * (y : ℂ)) = ((th t (Z.freq k) * y : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [this, mul_one]

theorem sum_eval_shift {K : ℕ} (t : ℕ) (ht : 0 < t) (Z : Band K) (dmp : Fin K → ℂ)
    (hf : ∀ k, ¬ (t : ℤ) ∣ Z.freq k) (c : ℝ) :
    ∑ l : Fin t, Z.eval t dmp ((l : ℕ) - c) = 0 := by
  unfold Band.eval
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  rw [← Complex.re_sum]
  simp only [← mul_sum]
  have h := sum_roots t ht (Z.freq k) (hf k) c
  have e : ∑ l : Fin t, cexp (I * (2 * (Real.pi : ℂ) * (Z.freq k : ℂ) / (t : ℂ) * ((((l : ℕ) : ℝ) - c : ℝ) : ℂ))) =
      ∑ l : Fin t, cexp (I * (2 * Real.pi * Z.freq k / t * (((l : ℕ) : ℂ) - c))) := by
    refine sum_congr rfl fun l _ => ?_
    push_cast; ring_nf
  rw [e, h, mul_zero, Complex.zero_re]

end Mldsa.LawG.VG.VglabelP
