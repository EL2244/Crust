import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Complex

namespace Mldsa.LawG.VG.VglabelP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma integral_cexp_std (s : ℝ) :
    ∫ y : ℝ, cexp (I * ((s : ℂ) * (y : ℂ))) ∂gaussian₁ = (Real.exp (-(s ^ 2 / 2)) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) s
  rw [charFun_apply_real] at h
  have e : (fun y : ℝ => cexp (I * ((s : ℂ) * (y : ℂ)))) = fun y : ℝ => cexp ((s : ℂ) * (y : ℂ) * I) := by
    funext y; ring_nf
  rw [e, h]
  push_cast
  congr 1
  simp

lemma integral_cexp_dot (w : ι → ℝ) (θ : ℝ) :
    ∫ y, cexp (I * ((θ : ℂ) * ((y ⬝ᵥ w : ℝ) : ℂ))) ∂gaussian ι = (Real.exp (-(θ ^ 2 * Graupel.Rejection.Abstract.normSq w / 2)) : ℂ) := by
  have e : (fun y : ι → ℝ => cexp (I * ((θ : ℂ) * ((y ⬝ᵥ w : ℝ) : ℂ)))) =
      fun y => ∏ i, cexp (I * (((θ * w i : ℝ) : ℂ) * ((y i : ℝ) : ℂ))) := by
    funext y
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct, ofReal_sum, ofReal_mul, Finset.mul_sum]
    refine sum_congr rfl fun i _ => by ring
  rw [e, gaussian, integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => cexp (I * (((θ * w i : ℝ) : ℂ) * (t : ℂ))))]
  simp only [integral_cexp_std]
  rw [← ofReal_prod, ← Real.exp_sum]
  congr 2
  unfold Graupel.Rejection.Abstract.normSq
  rw [Finset.mul_sum, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => by ring

lemma sum_roots (t : ℕ) (ht : 0 < t) (f : ℤ) (hf : ¬ (t : ℤ) ∣ f) (c : ℝ) :
    ∑ l : Fin t, cexp (I * (2 * Real.pi * f / t * ((l : ℕ) - c))) = 0 := by
  set ζ := cexp (I * (2 * Real.pi * f / t)) with hζ
  have hsplit : ∀ l : Fin t, cexp (I * (2 * Real.pi * f / t * ((l : ℕ) - c))) =
      cexp (-(I * (2 * Real.pi * f / t * c))) * ζ ^ (l : ℕ) := fun l => by
    rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hsplit, ← mul_sum]
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [hζ, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    apply hf
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h3 : (f : ℂ) = (t : ℂ) * n := by
      have h4 : (2 * Real.pi * I : ℂ) * (f / t) = (2 * Real.pi * I) * n := by
        linear_combination hn
      have h5 := mul_left_cancel₀ hc h4
      field_simp at h5
      linear_combination h5
    exact ⟨n, by exact_mod_cast h3⟩
  have hζt : ζ ^ t = 1 := by
    rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨f, ?_⟩
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  have hgeom : ∑ l : Fin t, ζ ^ (l : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => ζ ^ l), geom_sum_eq hζ1, hζt, sub_self, zero_div]
  rw [hgeom, mul_zero]

end Mldsa.LawG.VG.VglabelP
