import Graupel.Proof.Rejection.AdDefs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Ξ : Type} [Fintype Ξ]

section Src

variable (S : Graupel.Rejection.Abstract.Source Ξ ι)

lemma ex_add (f g : (ι → ℝ) → ℝ) : S.Ex (fun x => f x + g x) = S.Ex f + S.Ex g := by
  simp only [Graupel.Rejection.Abstract.Source.Ex, mul_add, sum_add_distrib]

lemma ex_mul (c : ℝ) (f : (ι → ℝ) → ℝ) : S.Ex (fun x => c * f x) = c * S.Ex f := by
  simp only [Graupel.Rejection.Abstract.Source.Ex, mul_sum]
  exact sum_congr rfl fun ξ _ => by ring

lemma ex_const (c : ℝ) : S.Ex (fun _ => c) = c := by
  simp only [Graupel.Rejection.Abstract.Source.Ex, ← sum_mul, S.sum_w, one_mul]

lemma ex_congr {f g : (ι → ℝ) → ℝ} (h : ∀ x, f x = g x) : S.Ex f = S.Ex g := by
  simp only [Graupel.Rejection.Abstract.Source.Ex, h]

lemma ex_meas {f : (ι → ℝ) → (ι → ℝ) → ℝ} (h : ∀ x, Measurable fun y => f y x) :
    Measurable fun y => S.Ex (f y) :=
  Finset.measurable_sum _ fun ξ _ => (h _).const_mul _

lemma ex_integrable {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → (ι → ℝ) → ℝ}
    (h : ∀ x, Integrable (fun t => f t x) μ) : Integrable (fun t => S.Ex (f t)) μ :=
  integrable_finsetSum _ fun ξ _ => (h _).const_mul _

lemma ex_integral {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → (ι → ℝ) → ℝ}
    (h : ∀ x, Integrable (fun t => f t x) μ) :
    ∫ t, S.Ex (f t) ∂μ = S.Ex fun x => ∫ t, f t x ∂μ := by
  simp only [Graupel.Rejection.Abstract.Source.Ex]
  rw [integral_finsetSum _ fun ξ _ => (h _).const_mul _]
  exact sum_congr rfl fun ξ _ => integral_const_mul _ _

end Src

lemma amgm {e N la : ℝ} (he : 0 < e) (hN : 0 ≤ N) (hla : 0 < la) :
    √N ≤ e * N / (2 * la) + la * e⁻¹ / 2 := by
  have hs := Real.sq_sqrt hN
  have key : 0 ≤ (e * √N - la) ^ 2 := sq_nonneg _
  have eq : e * N / (2 * la) + la * e⁻¹ / 2 = (e ^ 2 * N + la ^ 2) / (2 * la * e) := by
    field_simp
    try ring
  rw [eq, le_div_iff₀ (by positivity)]
  nlinarith

lemma abs_le_t (x t : ℝ) (q : ℕ) (ht : 0 < t) (hq : 1 ≤ q) :
    |x| ≤ t + √(x ^ (2 * q)) / t ^ (q - 1) := by
  have hs : √(x ^ (2 * q)) = |x| ^ q := by
    rw [show x ^ (2 * q) = (|x| ^ q) ^ 2 by rw [← abs_pow, sq_abs, ← pow_mul, mul_comm]]
    exact Real.sqrt_sq (pow_nonneg (abs_nonneg _) _)
  rw [hs]
  have htq : 0 < t ^ (q - 1) := pow_pos ht _
  by_cases h : |x| ≤ t
  · have : 0 ≤ |x| ^ q / t ^ (q - 1) := div_nonneg (pow_nonneg (abs_nonneg _) _) htq.le
    linarith
  · push_neg at h
    have h2 : t ^ (q - 1) ≤ |x| ^ (q - 1) := pow_le_pow_left₀ ht.le h.le _
    have h3 : |x| * t ^ (q - 1) ≤ |x| ^ q := by
      calc |x| * t ^ (q - 1) ≤ |x| * |x| ^ (q - 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |x| ^ q := by rw [← pow_succ']; congr 1; omega
    have : |x| ≤ |x| ^ q / t ^ (q - 1) := by rw [le_div_iff₀ htq]; exact h3
    linarith

end Mldsa.LawG.Ad.XL
