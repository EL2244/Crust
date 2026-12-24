import Graupel.Proof.Rejection.HermSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped Nat ENNReal NNReal

namespace Mldsa.LawG

lemma memLp_pow_γ1 (n : ℕ) : ∀ p : ℝ≥0, MemLp (fun x : ℝ => x ^ n) p gaussian₁ := by
  induction n with
  | zero => intro p; simpa using memLp_const (1 : ℝ)
  | succ n ih =>
    intro p
    have h1 := ih (2 * p)
    have h2 : MemLp id ((2 * p : ℝ≥0) : ℝ≥0∞) gaussian₁ := memLp_id_gaussianReal (2 * p)
    have : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := ⟨by
      push_cast
      rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
    have h3 : MemLp ((fun x : ℝ => x ^ n) * id) (p : ℝ≥0∞) gaussian₁ := h1.mul h2
    convert h3 using 1
    funext x
    simp [pow_succ]

theorem herm_polymem : HermSpec.PolyMem := by
  intro P p
  induction P using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [eval_add]
    exact ha.add hb
  | monomial n a => simpa [eval_monomial] using (memLp_pow_γ1 n p).const_mul a

lemma integrable_poly (P : ℝ[X]) : Integrable (fun x => P.eval x) gaussian₁ := by
  have := herm_polymem P 1
  simpa [memLp_one_iff_integrable] using this

noncomputable def Hp (k : ℕ) : ℝ[X] := (hermite k).map (algebraMap ℤ ℝ)

lemma He_eq_eval (k : ℕ) (x : ℝ) : He' k x = (Hp k).eval x := by
  unfold He' Hp
  rw [eval_map_algebraMap]

lemma Hp_succ (k : ℕ) : Hp (k + 1) = X * Hp k - derivative (Hp k) := by
  simp [Hp, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

lemma Hp_zero : Hp 0 = 1 := by simp [Hp]

lemma Hp_monic (k : ℕ) : (Hp k).Monic := (hermite_monic k).map _

lemma Hp_natDegree (k : ℕ) : (Hp k).natDegree = k := by
  rw [Hp, (hermite_monic k).natDegree_map, natDegree_hermite]

theorem herm_hmem : HermSpec.HMem := by
  intro k p
  have h1 : MemLp (He' k) p gaussian₁ := by
    have := herm_polymem (Hp k) p
    convert this using 1
    funext x
    exact He_eq_eval k x
  refine ⟨h1, ?_⟩
  have := h1.mul_const (√(k ! : ℝ))⁻¹
  exact this.congr_norm (this.aestronglyMeasurable.congr (ae_of_all _ fun x => by simp [h', div_eq_mul_inv]))
    (ae_of_all _ fun x => by simp [h', div_eq_mul_inv])

lemma hasDerivAt_pdf' (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹
  refine h2.congr_deriv ?_
  ring

lemma integrable_pdf_smul' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Integrable f gaussian₁) : Integrable (fun x => gaussianPDFReal 0 1 x • f x) := by
  have h := hf
  rw [gaussian₁, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h

theorem stein_general' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf : Integrable f gaussian₁) (hf' : Integrable f' gaussian₁)
    (hxf : Integrable (fun x => x • f x) gaussian₁) : ∫ x, x • f x ∂gaussian₁ = ∫ x, f' x ∂gaussian₁ := by
  have hD : ∀ x, HasDerivAt (fun x => gaussianPDFReal 0 1 x • f x)
      (gaussianPDFReal 0 1 x • (f' x - x • f x)) x := by
    intro x
    refine ((hasDerivAt_pdf' x).smul (hd x)).congr_deriv ?_
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hD (integrable_pdf_smul' (hf'.sub hxf))
    (integrable_pdf_smul' hf)
  rw [← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_sub hf' hxf] at h0
  exact (sub_eq_zero.mp h0).symm

lemma stein_poly (P : ℝ[X]) : ∫ x, (X * P).eval x ∂gaussian₁ = ∫ x, P.derivative.eval x ∂gaussian₁ := by
  have := stein_general' (f := fun x => P.eval x) (f' := fun x => P.derivative.eval x)
    (fun x => P.hasDerivAt x) (integrable_poly P) (integrable_poly _)
    ((integrable_poly (X * P)).congr (ae_of_all _ fun x => by simp))
  simpa using this

theorem herm_stein : HermSpec.Stein := by
  intro k P
  have h := stein_poly (Hp k * P)
  have e1 : ∀ x, He' (k + 1) x * P.eval x
      = (X * (Hp k * P)).eval x - (derivative (Hp k) * P).eval x := by
    intro x; rw [He_eq_eval, Hp_succ]; simp; ring
  have e2 : ∀ x, He' k x * P.derivative.eval x
      = (derivative (Hp k * P)).eval x - (derivative (Hp k) * P).eval x := by
    intro x; rw [He_eq_eval]; simp
  simp_rw [e1, e2]
  rw [integral_sub (integrable_poly _) (integrable_poly _),
    integral_sub (integrable_poly _) (integrable_poly _), h]

lemma moment_succ_succ (n : ℕ) : ∫ x, x ^ (n + 2) ∂gaussian₁ = (n + 1 : ℝ) * ∫ x, x ^ n ∂gaussian₁ := by
  have h := stein_poly (X ^ (n + 1))
  rw [← integral_const_mul]
  have e1 : ∀ x : ℝ, (X * X ^ (n + 1) : ℝ[X]).eval x = x ^ (n + 2) := fun x => by simp; ring
  have e2 : ∀ x : ℝ, (derivative (X ^ (n + 1) : ℝ[X])).eval x = (n + 1 : ℝ) * x ^ n :=
    fun x => by simp [derivative_X_pow]
  simpa only [e1, e2] using h

theorem herm_moments : HermSpec.Moments := by
  intro j
  induction j with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring, moment_succ_succ, ih.1]
      cases n with
      | zero => simp
      | succ m =>
        rw [show 2 * (m + 1) + 2 - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        push_cast; ring
    · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, moment_succ_succ, ih.2, mul_zero]

lemma integral_He_mul (j : ℕ) (Q : ℝ[X]) :
    ∫ x, He' j x * Q.eval x ∂gaussian₁ = ∫ x, (derivative^[j] Q).eval x ∂gaussian₁ := by
  induction j generalizing Q with
  | zero => simp [He_eq_eval, Hp_zero]
  | succ n ih => rw [herm_stein n Q, ih, Function.iterate_succ_apply]

lemma iterate_derivative_Hp (k : ℕ) : derivative^[k] (Hp k) = C (k ! : ℝ) := by
  have hd : (derivative^[k] (Hp k)).natDegree ≤ 0 := by
    have := natDegree_iterate_derivative (Hp k) k
    rw [Hp_natDegree] at this
    omega
  rw [eq_C_of_natDegree_le_zero hd, coeff_iterate_derivative]
  have : (Hp k).coeff k = 1 := by
    have := (Hp_monic k).coeff_natDegree
    rwa [Hp_natDegree] at this
  simp [this, Nat.descFactorial_self]

lemma integral_He_He_lt {j k : ℕ} (h : k < j) : ∫ x, He' j x * He' k x ∂gaussian₁ = 0 := by
  simp_rw [He_eq_eval k]
  rw [integral_He_mul, iterate_derivative_eq_zero (by rw [Hp_natDegree]; exact h)]
  simp

lemma integral_He_He (j k : ℕ) : ∫ x, He' j x * He' k x ∂gaussian₁ = if j = k then (k ! : ℝ) else 0 := by
  rcases lt_trichotomy j k with h | h | h
  · rw [if_neg h.ne, ← integral_He_He_lt h]
    simp_rw [mul_comm]
  · subst h
    rw [if_pos rfl]
    have : ∀ x, He' j x * He' j x = He' j x * (Hp j).eval x := fun x => by rw [← He_eq_eval]
    simp_rw [this]
    rw [integral_He_mul, iterate_derivative_Hp]
    simp
  · rw [if_neg h.ne', integral_He_He_lt h]

theorem herm_ortho : HermSpec.Ortho := by
  intro j k
  have e : ∀ x, h' j x * h' k x = (√(j ! : ℝ) * √(k ! : ℝ))⁻¹ * (He' j x * He' k x) := by
    intro x; unfold h'; ring
  simp_rw [e]
  rw [integral_const_mul, integral_He_He]
  split_ifs with hjk
  · subst hjk
    have hp : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    rw [Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp

end Mldsa.LawG
