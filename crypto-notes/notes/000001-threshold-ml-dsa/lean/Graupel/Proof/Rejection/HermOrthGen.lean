import Graupel.Proof.Rejection.HermAlg
import Graupel.Proof.Rejection.HermOrth
open Graupel.Rejection.Abstract Mldsa.LawG.HermSpec

open MeasureTheory ProbabilityTheory Finset
open scoped Nat ENNReal NNReal

namespace Mldsa.LawG

lemma norm_xig' (x g : ℝ) : ‖(x : ℂ) + Complex.I * g‖ ≤ |x| + |g| := by
  refine (norm_add_le _ _).trans ?_
  simp

lemma integrable_exp_abs' (t : ℝ) : Integrable (fun g : ℝ => Real.exp (t * |g|)) gaussian₁ := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.exp_pos (t * g)
  have h2 := Real.exp_pos (-t * g)
  simp only [Pi.add_apply]
  rcases abs_cases g with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith
  · rw [h, show t * -g = -t * g by ring]; linarith

lemma pow_le_fact_mul_exp' {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : u ^ k ≤ k ! * Real.exp u := by
  have := Real.pow_div_factorial_le_exp u hu k
  have hp : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rwa [div_le_iff₀ hp, mul_comm] at this

lemma integrable_pow_mul_xig' (x : ℝ) (j k : ℕ) :
    Integrable (fun g : ℝ => (g : ℂ) ^ j * ((x : ℂ) + Complex.I * g) ^ k) gaussian₁ := by
  refine ((integrable_exp_abs' 1).const_mul (((j + k)! : ℝ) * Real.exp |x|)).mono'
    (by fun_prop) (ae_of_all _ fun g => ?_)
  have h1 : ‖(g : ℂ) ^ j * ((x : ℂ) + Complex.I * g) ^ k‖ ≤ (|x| + |g|) ^ (j + k) := by
    rw [norm_mul, norm_pow, norm_pow, pow_add]
    have : ‖(g : ℂ)‖ ≤ |x| + |g| := by simp
    gcongr
    exact norm_xig' x g
  refine h1.trans ((pow_le_fact_mul_exp' (by positivity) _).trans (le_of_eq ?_))
  rw [Real.exp_add, one_mul]; ring

lemma integrable_xig' (x : ℝ) (k : ℕ) :
    Integrable (fun g : ℝ => ((x : ℂ) + Complex.I * g) ^ k) gaussian₁ := by
  simpa using integrable_pow_mul_xig' x 0 k

lemma stein_xig' (x : ℝ) (k : ℕ) :
    ∫ g, (g : ℂ) * ((x : ℂ) + Complex.I * (g : ℝ)) ^ (k + 1) ∂gaussian₁ =
      ((k : ℂ) + 1) * Complex.I * ∫ g, ((x : ℂ) + Complex.I * (g : ℝ)) ^ k ∂gaussian₁ := by
  have hd : ∀ g : ℝ, HasDerivAt (fun g : ℝ => ((x : ℂ) + Complex.I * g) ^ (k + 1))
      (((k : ℂ) + 1) * Complex.I * ((x : ℂ) + Complex.I * g) ^ k) g := by
    intro g
    have h1 : HasDerivAt (fun z : ℂ => ((x : ℂ) + Complex.I * z) ^ (k + 1))
        (((k : ℂ) + 1) * Complex.I * ((x : ℂ) + Complex.I * g) ^ k) (g : ℂ) := by
      refine ((((hasDerivAt_id (g : ℂ)).const_mul Complex.I).const_add (x : ℂ)).pow
        (k + 1)).congr_deriv ?_
      simp
      ring
    exact h1.comp_ofReal
  have := stein_general' hd (integrable_xig' x _) ((integrable_xig' x k).const_mul _)
    (by simpa using integrable_pow_mul_xig' x 1 (k + 1))
  rw [integral_const_mul] at this
  simpa using this

theorem herm_wick' : Wick' := by
  intro k x
  induction k using Nat.twoStepInduction with
  | zero => simp [He_zero']
  | one =>
    have hg : Integrable (fun g : ℝ => (g : ℂ)) gaussian₁ := by simpa using integrable_pow_mul_xig' x 1 0
    simp only [He_one', pow_one]
    rw [integral_add (integrable_const _) (hg.const_mul _), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal,
      integral_id_gaussianReal]
    simp
  | more n h0 h1 =>
    have e : ∀ g : ℝ, ((x : ℂ) + Complex.I * g) ^ (n + 2) = x * ((x : ℂ) + Complex.I * g) ^ (n + 1)
        + Complex.I * ((g : ℂ) * ((x : ℂ) + Complex.I * g) ^ (n + 1)) := fun g => by ring
    simp_rw [e]
    have hi : Integrable (fun g : ℝ => (g : ℂ) * ((x : ℂ) + Complex.I * g) ^ (n + 1)) gaussian₁ := by
      simpa using integrable_pow_mul_xig' x 1 (n + 1)
    rw [integral_add ((integrable_xig' x _).const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, stein_xig', ← h0, ← h1, He_succ_succ']
    push_cast
    linear_combination (-((n : ℂ) + 1) * (He' n x : ℂ)) * Complex.I_mul_I

theorem herm_genc' : GenC' := by
  intro x s
  set F : ℕ → ℝ → ℂ := fun k g => (s * ((x : ℂ) + Complex.I * g)) ^ k / (k ! : ℂ) with hF
  have hsum : ∀ g : ℝ, HasSum (fun k => F k g) (Complex.exp (s * ((x : ℂ) + Complex.I * g))) := by
    intro g
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hbs : ∀ g : ℝ, HasSum (fun k => (‖s‖ * (|x| + |g|)) ^ k / (k ! : ℝ))
      (Real.exp (‖s‖ * (|x| + |g|))) := by
    intro g
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have key := hasSum_integral_of_dominated_convergence (μ := gaussian₁) (F := F)
    (f := fun g : ℝ => Complex.exp (s * ((x : ℂ) + Complex.I * g)))
    (fun k g => (‖s‖ * (|x| + |g|)) ^ k / (k ! : ℝ))
    (fun k => by simp only [hF]; fun_prop)
    (fun k => ae_of_all _ fun g => by
      simp only [hF, norm_div, norm_pow, norm_mul, Complex.norm_natCast]
      gcongr
      exact norm_xig' x g)
    (ae_of_all _ fun g => (hbs g).summable)
    (by
      simp_rw [fun g => (hbs g).tsum_eq, mul_add, Real.exp_add]
      exact (integrable_exp_abs' ‖s‖).const_mul _)
    (ae_of_all _ hsum)
  have e1 : ∀ k, ∫ g, F k g ∂gaussian₁ = ((He' k x : ℝ) : ℂ) * s ^ k / (k ! : ℂ) := by
    intro k
    simp only [hF, mul_pow]
    rw [integral_div, integral_const_mul, ← herm_wick' k x, mul_comm]
  have e2 : ∫ g, Complex.exp (s * ((x : ℂ) + Complex.I * (g : ℝ))) ∂gaussian₁
      = Complex.exp (s * x - s ^ 2 / 2) := by
    have hm := complexMGF_id_gaussianReal (μ := 0) (v := 1) (s * Complex.I)
    simp only [complexMGF, id] at hm
    have e : ∀ g : ℝ, Complex.exp (s * ((x : ℂ) + Complex.I * g))
        = Complex.exp (s * x) * Complex.exp (s * Complex.I * g) := fun g => by
      rw [← Complex.exp_add]; congr 1; ring
    simp_rw [e]
    rw [integral_const_mul, hm, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (s ^ 2 / 2) * Complex.I_mul_I
  simp_rw [e1, e2] at key
  exact key

end Mldsa.LawG
