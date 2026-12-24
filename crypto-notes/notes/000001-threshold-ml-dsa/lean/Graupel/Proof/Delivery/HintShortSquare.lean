import Common.Tools.Mean
open Common
/-! # Graupel: the exponential moment of a squared length

If each linear form of a random vector has at most the exponential moments of a normal value, the squared length has at
most those of a sum of squared normal values. The proof writes exp (l z ^ 2) as a Gaussian integral of exp (t z), one
coordinate at a time. -/
noncomputable section
namespace Graupel.Luck.Hint.Short
open Classical Finset Function Real MeasureTheory
open scoped ENNReal
variable {α ι : Type}

theorem gauss_line {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (exp (-b * x ^ 2 + t * x)) = .ofReal (√(π / b) * exp (t ^ 2 / (4 * b))) := by
  have e (x : ℝ) : ENNReal.ofReal (exp (-b * x ^ 2 + t * x)) =
      .ofReal (exp (t ^ 2 / (4 * b))) * .ofReal (exp (-b * (x - t / (2 * b)) ^ 2)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    field_simp
    ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self (fun y : ℝ => ENNReal.ofReal (exp (-b * y ^ 2))),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb) (ae_of_all _ fun _ => (exp_pos _).le),
    integral_gaussian, ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
theorem mean_lintegral [Countable α] (p : PMF α) {F : α → ℝ → ℝ≥0∞} (hF : ∀ a, Measurable (F a)) :
    mean p (fun a => ∫⁻ x, F a x) = ∫⁻ x, mean p fun a => F a x := by
  unfold mean
  rw [lintegral_tsum fun a => ((hF a).const_mul _).aemeasurable]
  exact tsum_congr fun a => (lintegral_const_mul _ (hF a)).symm
variable [Fintype ι] [DecidableEq ι]
theorem split_at {T : Finset ι} {j : ι} (hj : j ∉ T) (u : ι → ℝ) (w : ι → ℝ → ℝ) (g : ι → ℝ) : ∃ R,
    (∑ i, if i ∈ insert j T then u i else w i (g i)) = u j + R ∧
    ∀ y, (∑ i, if i ∈ T then u i else w i (update g j y i)) = w j y + R := by
  refine ⟨∑ i ∈ univ.erase j, if i ∈ T then u i else w i (g i), ?_, fun y => ?_⟩
  · rw [← add_sum_erase _ _ (mem_univ j), if_pos (mem_insert_self _ _)]
    exact congrArg _ (sum_congr rfl fun i hi => by simp [ne_of_mem_erase hi])
  · rw [← add_sum_erase _ _ (mem_univ j), if_neg hj, update_self]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])

theorem square_step [Countable α] (p : PMF α) (Z : α → ι → ℝ) {K : ℝ≥0∞} {v l : ℝ} (b : ι → ℝ) (hl : 0 ≤ l)
    (hv : 2 * l * v < 1) (hK : K ≠ ⊤) (h : ∀ g : ι → ℝ, mean p (fun a => .ofReal (exp (∑ i, g i * Z a i))) ≤
      K * .ofReal (exp (∑ i, (v * g i ^ 2 / 2 + b i * g i)))) (T : Finset ι) (g : ι → ℝ) :
    mean p (fun a => .ofReal (exp (∑ i, if i ∈ T then l * Z a i ^ 2 else g i * Z a i))) ≤
      K * .ofReal ((√(1 - 2 * l * v))⁻¹ ^ #T *
        exp (∑ i, if i ∈ T then l * b i ^ 2 / (1 - 2 * l * v) else v * g i ^ 2 / 2 + b i * g i)) := by
  induction T using Finset.induction_on generalizing g with
  | empty => simpa using h g
  | insert j T hj ih =>
    have gap : 0 < 1 - 2 * l * v := by linarith
    have root : √(2 * l) ^ 2 = 2 * l := sq_sqrt (by positivity)
    have base : 0 < √(π / (1 / 2)) := by positivity
    obtain ⟨R, e₁, e₂⟩ := split_at hj (fun i => l * b i ^ 2 / (1 - 2 * l * v)) (fun i y => v * y ^ 2 / 2 + b i * y) g
    have open_up (a : α) : ENNReal.ofReal (exp (∑ i, if i ∈ insert j T then l * Z a i ^ 2 else g i * Z a i)) =
        .ofReal (√(π / (1 / 2)))⁻¹ * ∫⁻ x : ℝ, .ofReal (exp (-(1 / 2) * x ^ 2)) *
          .ofReal (exp (∑ i, if i ∈ T then l * Z a i ^ 2 else update g j (√(2 * l) * x) i * Z a i)) := by
      obtain ⟨Q, f₁, f₂⟩ := split_at hj (fun i => l * Z a i ^ 2) (fun i y => y * Z a i) g
      have inner (x : ℝ) : ENNReal.ofReal (exp (-(1 / 2) * x ^ 2)) * .ofReal (exp (√(2 * l) * x * Z a j + Q)) =
          .ofReal (exp Q) * .ofReal (exp (-(1 / 2) * x ^ 2 + √(2 * l) * Z a j * x)) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
        congr 2; ring
      simp only [f₁, f₂, inner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gauss_line (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), mul_left_comm (exp Q), inv_mul_cancel_left₀ base.ne', ← exp_add, mul_pow, root]
      congr 2; ring
    have meas (a : α) : Measurable fun x : ℝ => ENNReal.ofReal (exp (-(1 / 2) * x ^ 2)) *
        .ofReal (exp (∑ i, if i ∈ T then l * Z a i ^ 2 else update g j (√(2 * l) * x) i * Z a i)) := by
      obtain ⟨Q, -, f₂⟩ := split_at hj (fun i => l * Z a i ^ 2) (fun i y => y * Z a i) g
      simp only [f₂]
      fun_prop
    simp only [open_up, mean_mul]
    rw [mean_lintegral p meas]
    simp only [mean_mul]
    refine (mul_le_mul' le_rfl (lintegral_mono fun x => mul_le_mul' le_rfl (ih _))).trans (le_of_eq ?_)
    have inner (x : ℝ) : ENNReal.ofReal (exp (-(1 / 2) * x ^ 2)) * (K * .ofReal ((√(1 - 2 * l * v))⁻¹ ^ #T *
        exp (v * (√(2 * l) * x) ^ 2 / 2 + b j * (√(2 * l) * x) + R))) = (K * .ofReal ((√(1 - 2 * l * v))⁻¹ ^ #T * exp R)) *
          .ofReal (exp (-((1 - 2 * l * v) / 2) * x ^ 2 + √(2 * l) * b j * x)) := by
      rw [mul_left_comm, mul_assoc K, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        mul_left_comm (exp _), mul_assoc (_ ^ #T), ← exp_add, ← exp_add, mul_pow, root]
      congr 4; ring
    simp only [e₁, e₂, inner]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top), gauss_line (by positivity), mul_assoc,
      mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), card_insert_of_notMem hj]
    congr 2
    have ratio : √(π / ((1 - 2 * l * v) / 2)) = √(π / (1 / 2)) * (√(1 - 2 * l * v))⁻¹ := by
      rw [← sqrt_inv, ← sqrt_mul (by positivity)]
      congr 1
      field_simp
    have top : (√(2 * l) * b j) ^ 2 / (4 * ((1 - 2 * l * v) / 2)) = l * b j ^ 2 / (1 - 2 * l * v) := by
      rw [mul_pow, root]; field_simp; ring
    rw [ratio, top, exp_add, pow_succ]
    generalize (√(1 - 2 * l * v))⁻¹ = c
    field_simp
    ring
/-- The exponential moment of the squared length, for a centre b and a variance v. -/
theorem square_mgf [Countable α] (p : PMF α) (Z : α → ι → ℝ) {K : ℝ≥0∞} {v l : ℝ} (b : ι → ℝ) (hl : 0 ≤ l)
    (hv : 2 * l * v < 1) (hK : K ≠ ⊤) (h : ∀ g : ι → ℝ, mean p (fun a => .ofReal (exp (∑ i, g i * Z a i))) ≤
      K * .ofReal (exp (∑ i, (v * g i ^ 2 / 2 + b i * g i)))) :
    mean p (fun a => .ofReal (exp (l * ∑ i, Z a i ^ 2))) ≤
      K * .ofReal ((√(1 - 2 * l * v))⁻¹ ^ Fintype.card ι * exp (l * (∑ i, b i ^ 2) / (1 - 2 * l * v))) := by
  simpa only [mem_univ, if_true, card_univ, ← mul_sum, ← sum_div] using square_step p Z b hl hv hK h univ 0
end Graupel.Luck.Hint.Short
