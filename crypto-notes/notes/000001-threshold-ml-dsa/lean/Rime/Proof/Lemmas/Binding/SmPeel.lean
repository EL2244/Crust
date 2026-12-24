import Rime.Proof.Lemmas.Binding.SmInst
open Rime.Lemmas.Hints

open scoped ENNReal Classical
open Finset

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding

section gauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cw (s t : ι → ℝ) : ι → ℝ := fun i => s i * t i / √(s i ^ 2 + t i ^ 2)
noncomputable def cc (s t μ ν : ι → ℝ) (Z : ι → ℤ) : ι → ℝ :=
  fun i => (t i ^ 2 * μ i + s i ^ 2 * ((Z i : ℝ) - ν i)) / (s i ^ 2 + t i ^ 2)

theorem cw_pos {s t : ι → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (i : ι) : 0 < cw s t i := by
  have := hs i; have := ht i; unfold cw; positivity

theorem cw_sq {s t : ι → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (i : ι) :
    cw s t i ^ 2 = s i ^ 2 * t i ^ 2 / (s i ^ 2 + t i ^ 2) := by
  have := hs i; have := ht i
  unfold cw; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]

theorem gauss_cond_eq {s t : ι → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (μ ν : ι → ℝ) (Z z : ι → ℤ) :
    Dpmf s μ hs z * Dpmf t ν ht (Z - z)
      = ENNReal.ofReal (∏ i, Real.exp (-((Z i : ℝ) - ν i - μ i) ^ 2 / (2 * (s i ^ 2 + t i ^ 2))) *
          theta (cw s t i) (cc s t μ ν Z i) / (theta (s i) (μ i) * theta (t i) (ν i)))
        * Dpmf (cw s t) (cc s t μ ν Z) (cw_pos hs ht) z := by
  have hk : ∀ i, 0 ≤ Real.exp (-((Z i : ℝ) - ν i - μ i) ^ 2 / (2 * (s i ^ 2 + t i ^ 2))) *
      theta (cw s t i) (cc s t μ ν Z i) / (theta (s i) (μ i) * theta (t i) (ν i)) := fun i => by
    have := theta_nonneg (cw s t i) (cc s t μ ν Z i)
    have := theta_nonneg (s i) (μ i)
    have := theta_nonneg (t i) (ν i)
    positivity
  rw [Dpmf_apply, Dpmf_apply, Dpmf_apply,
    ← ENNReal.ofReal_mul (prod_nonneg fun i _ => dpm_nonneg _ _ _),
    ← ENNReal.ofReal_mul (prod_nonneg fun i _ => hk i), ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h1 := (theta_pos (hs i) (μ i)).ne'
  have h2 := (theta_pos (ht i) (ν i)).ne'
  have h3 := (theta_pos (cw_pos hs ht i) (cc s t μ ν Z i)).ne'
  have e : rho (s i) ((z i : ℝ) - μ i) * rho (t i) ((((Z - z) i : ℤ) : ℝ) - ν i)
      = Real.exp (-((Z i : ℝ) - ν i - μ i) ^ 2 / (2 * (s i ^ 2 + t i ^ 2))) *
        rho (cw s t i) ((z i : ℝ) - cc s t μ ν Z i) := by
    unfold rho
    rw [← Real.exp_add, ← Real.exp_add, cw_sq hs ht]
    congr 1
    have := hs i; have := ht i
    simp only [cc, Pi.sub_apply, Int.cast_sub]
    field_simp
    ring
  unfold dpm
  rw [div_mul_div_comm, e]
  field_simp

end gauss

end Rime.Lemmas.Binding
