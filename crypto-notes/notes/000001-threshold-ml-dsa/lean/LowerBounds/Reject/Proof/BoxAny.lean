import LowerBounds.Reject.Proof.BoxBounds
import LowerBounds.Reject.Proof.Moments
/-! # Boxes of any widths

If the inner intervals are wide together, their sum misses the verifier's bound in one case of 73 on each coefficient.
If they are narrow together, the fractions `x_j / a_j` that the parties keep are small. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

variable {T : ℕ}

theorem boxFactor_empty (a η : Fin T → ℕ) (j : Fin T) (h : a j ≤ 49 * η j) : boxFactor a η = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun w => if_neg fun hw => ?_
  have := hw.1 j
  omega

theorem boxFactor_le (a η x : Fin T → ℕ) (ha : ∀ j, 1 ≤ a j) (hx : ∀ j, a j = x j + 49 * η j) :
    (boxFactor a η).toReal ≤ (∏ j, (2 * a j : ℝ)⁻¹) * tot x fun s => if |s| ≤ 1048182 + T then 1 else 0 := by
  unfold boxFactor
  have hK : ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    refine ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.2 ?_
    have := ha j
    exact_mod_cast (by omega : 2 * a j ≠ 0)
  rw [tsum_eq_sum (s := Fintype.piFinset fun j => Icc (-(x j : ℤ) + 1) (x j))]
  · rw [ENNReal.toReal_sum fun w _ => by split_ifs; exacts [hK, ENNReal.zero_ne_top]]
    unfold tot
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    beta_reduce
    have hK0 : 0 ≤ ∏ j, (2 * a j : ℝ)⁻¹ := prod_nonneg fun j _ => by positivity
    by_cases hc : (∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ w j ∧ w j ≤ a j - 49 * η j) ∧ |∑ j, w j| < 524092
    · have h1 : |∑ j, (2 * (w j : ℝ) - 1)| ≤ 1048182 + T := by
        have h2 := abs_lt.1 hc.2
        have h3 : (-524091 : ℝ) ≤ ∑ j, (w j : ℝ) := by exact_mod_cast (by omega : (-524091 : ℤ) ≤ ∑ j, w j)
        have h4 : ∑ j, (w j : ℝ) ≤ 524091 := by exact_mod_cast (by omega : ∑ j, w j ≤ (524091 : ℤ))
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, abs_le]
        have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
        constructor <;> linarith
      rw [if_pos hc, if_pos h1, mul_one, ENNReal.toReal_prod]
      refine le_of_eq (prod_congr rfl fun j _ => ?_)
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; rfl
    · rw [if_neg hc, ENNReal.toReal_zero]
      refine mul_nonneg hK0 ?_
      split_ifs <;> norm_num
  · intro w hw
    refine if_neg fun hc => hw ?_
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := hc.1 j
    have h2 := hx j
    rw [mem_Icc]; omega

theorem boxFactor_ne_top (a η : Fin T → ℕ) (ha : ∀ j, 1 ≤ a j) : boxFactor a η ≠ ⊤ := by
  unfold boxFactor
  rw [tsum_eq_sum (s := Fintype.piFinset fun j => Icc (-(a j : ℤ)) (a j))]
  · refine ENNReal.sum_ne_top.2 fun w _ => ?_
    split_ifs
    · refine ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.2 ?_
      have := ha j
      exact_mod_cast (by omega : 2 * a j ≠ 0)
    · exact ENNReal.zero_ne_top
  · intro w hw
    refine if_neg fun hc => hw ?_
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := hc.1 j
    rw [mem_Icc]; omega

/-- Narrow intervals: the kept fractions are small. -/
theorem narrow (x : Fin T → ℕ) (hx : ∀ j, 1 ≤ x j) (η₀ : ℕ) (hη : η₀ ≤ 4) (hT : T ≤ 1000)
    (hV : 5 * var' x < 6 * (1048182 + T : ℝ) ^ 2) :
    (η₀ : ℝ) * T * √T / 16 ≤ 1280 * ∑ j, (49 * η₀ : ℝ) / (x j + 49 * η₀) := by
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · subst h0; simp
  have hne : Nonempty (Fin T) := ⟨⟨0, h0⟩⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast h0
  have hT1 : (T : ℝ) ≤ 1000 := by exact_mod_cast hT
  have hη0 : (0 : ℝ) ≤ η₀ := Nat.cast_nonneg _
  have hη4 : (η₀ : ℝ) ≤ 4 := by exact_mod_cast hη
  have hxp : ∀ j, (0 : ℝ) < x j + 49 * η₀ := fun j => by
    have : (1 : ℝ) ≤ x j := by exact_mod_cast hx j
    linarith
  set r := √(T : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hT0
  have hrr : r * r = T := Real.mul_self_sqrt hT0.le
  have hr32 : r ≤ 32 := by nlinarith
  have hsq : ∑ j, (x j : ℝ) ^ 2 ≤ 995400 ^ 2 := by
    have e : var' x = (4 * ∑ j, (x j : ℝ) ^ 2 - T) / 3 := by
      unfold var'
      rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (1048182 + T : ℝ) ^ 2 ≤ 1049182 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [e] at hV
    norm_num at this ⊢
    linarith
  have hsum : ∑ j, (x j : ℝ) ≤ r * 995400 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin T))) (f := fun j => (x j : ℝ))
    rw [card_univ, Fintype.card_fin] at h1
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc _ ≤ (T : ℝ) * ∑ j, (x j : ℝ) ^ 2 := h1
      _ ≤ T * 995400 ^ 2 := mul_le_mul_of_nonneg_left hsq hT0.le
      _ = (r * 995400) ^ 2 := by rw [← hrr]; ring
  have hA : ∑ j, ((x j : ℝ) + 49 * η₀) ≤ r * 1003520 := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hrr]
    have : r * η₀ ≤ 32 * 4 := mul_le_mul hr32 hη4 hη0 (by norm_num)
    nlinarith
  have hApos : 0 < ∑ j, ((x j : ℝ) + 49 * η₀) := sum_pos (fun j _ => hxp j) univ_nonempty
  have hcs := sq_sum_div_le_sum_sq_div univ (fun _ : Fin T => (1 : ℝ)) (fun j _ => hxp j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_pow] at hcs
  have h2 : (T : ℝ) ^ 2 / (r * 1003520) ≤ ∑ j, 1 / ((x j : ℝ) + 49 * η₀) :=
    (div_le_div_of_nonneg_left (by positivity) hApos hA).trans hcs
  have h3 : ∑ j, (49 * η₀ : ℝ) / (x j + 49 * η₀) = 49 * η₀ * ∑ j, 1 / ((x j : ℝ) + 49 * η₀) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h4 : (η₀ : ℝ) * T * r / 16 = 1280 * (49 * η₀ * ((T : ℝ) ^ 2 / (r * 1003520))) := by
    rw [← hrr]; field_simp; ring
  rw [h3, h4]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)

theorem boxFactor_pow_le (a η : Fin T → ℕ) (η₀ : ℕ) (hT : T ≤ 1000) (hη : η₀ ≤ 4) (hη' : ∀ j, η₀ ≤ η j)
    (ha : ∀ j, 1 ≤ a j) :
    (boxFactor a η).toReal ^ 1280 ≤ Real.exp (-min (η₀ * T * √T / 16) (35 / 2)) := by
  by_cases hE : ∃ j, a j ≤ 49 * η j
  · obtain ⟨j, hj⟩ := hE
    rw [boxFactor_empty a η j hj, ENNReal.toReal_zero, zero_pow (by norm_num)]
    exact (Real.exp_pos _).le
  push Not at hE
  let x : Fin T → ℕ := fun j => a j - 49 * η j
  have hxa : ∀ j, a j = x j + 49 * η j := fun j => by have := hE j; simp only [x]; omega
  have hx : ∀ j, 1 ≤ x j := fun j => by have := hE j; simp only [x]; omega
  have hf := boxFactor_le a η x ha hxa
  have hf0 : 0 ≤ (boxFactor a η).toReal := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ ∏ j, (2 * a j : ℝ)⁻¹ := prod_nonneg fun j _ => by positivity
  have hKP : (∏ j, (2 * a j : ℝ)⁻¹) * size' x ≤ Real.exp (-∑ j, (49 * η₀ : ℝ) / (x j + 49 * η₀)) := by
    unfold size'
    rw [← prod_mul_distrib, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have h1 : (1 : ℝ) ≤ x j := by exact_mod_cast hx j
    have h2 : (a j : ℝ) = x j + 49 * η j := by exact_mod_cast hxa j
    have h3 : (η₀ : ℝ) ≤ η j := by exact_mod_cast hη' j
    have h4 : (0 : ℝ) ≤ η₀ := Nat.cast_nonneg _
    have h5 : (2 * a j : ℝ)⁻¹ * (2 * x j) ≤ x j / (x j + 49 * η₀) := by
      have : (2 * a j : ℝ)⁻¹ * (2 * x j) = x j / a j := by
        have : (a j : ℝ) ≠ 0 := by linarith
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have h6 : (x j : ℝ) / (x j + 49 * η₀) = -((49 * η₀ : ℝ) / (x j + 49 * η₀)) + 1 := by
      have : (x j : ℝ) + 49 * η₀ ≠ 0 := by linarith
      field_simp; ring
    exact h5.trans (h6.le.trans (Real.add_one_le_exp _))
  have key : ∀ t m : ℝ, (boxFactor a η).toReal ≤ Real.exp (-t) → m ≤ 1280 * t →
      (boxFactor a η).toReal ^ 1280 ≤ Real.exp (-m) := by
    intro t m h1 h2
    refine (pow_le_pow_left₀ hf0 h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  by_cases hV : 6 * (1048182 + T : ℝ) ^ 2 ≤ 5 * var' x
  · have h1 := inside_le x hx (1048182 + T) (by positivity) hV
    have h2 : (∏ j, (2 * a j : ℝ)⁻¹) * size' x ≤ 1 := by
      refine hKP.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (sum_nonneg fun j _ => by positivity)))
    refine key (1 / 73) _ ?_ ((min_le_right _ _).trans (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h1 hK0
    have h4 := Real.add_one_le_exp (-(1 / 73 : ℝ))
    nlinarith
  · push Not at hV
    have h1 : tot x (fun s => if |s| ≤ 1048182 + T then 1 else 0) ≤ size' x := by
      rw [← (moments x hx).1]
      exact tot_mono x fun s => by split_ifs <;> norm_num
    exact key _ _ (hf.trans ((mul_le_mul_of_nonneg_left h1 hK0).trans hKP))
      ((min_le_left _ _).trans (narrow x hx η₀ hη hT hV))

theorem boxAnyWidths_holds : BoxAnyWidths := by
  intro T c κ η a η₀ acc hc hT hη hκ ha hacc hkf hl
  have h := local_bound (fun j => boxParty c (κ j) (a j)) Verifies acc hacc hkf hl
  rw [boxExact_holds T c κ η a hc (fun j => (hκ j).1) ha] at h
  refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (boxFactor_ne_top a η ha)) h).trans ?_
  rw [ENNReal.toReal_pow]
  exact boxFactor_pow_le a η η₀ hT hη (fun j => (hκ j).2) ha

end LowerBounds.Reject
