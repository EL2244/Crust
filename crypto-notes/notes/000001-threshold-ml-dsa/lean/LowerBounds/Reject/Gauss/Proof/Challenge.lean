import LowerBounds.Reject.Gauss.Statement
/-! # ML-DSA's challenges and the curve meet the model's conditions

A challenge's matrix has 49 entries `±1` in each row and column. A hard pair lies above the line through the point
`(1.41, 6.3)` with slope `-17/11` in logarithms, which fixes the weights 11/28 and 17/28 of the two blocks. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open Real Finset

variable {c : Fin 256 → ℤ}

theorem negacyclic_sq (c : Fin 256 → ℤ) (a b : Fin 256) : negacyclic c a b ^ 2 = (c (a - b) : ℝ) ^ 2 := by
  unfold negacyclic; split_ifs <;> ring

theorem sum_sq_challenge (hc : IsChallenge c) : ∑ k, (c k : ℝ) ^ 2 = 49 := by
  have : ∀ k, (c k : ℝ) ^ 2 = if c k ≠ 0 then 1 else 0 := fun k => by
    rcases hc.1 k with h | h | h <;> simp [h]
  simp_rw [this]
  rw [sum_boole]
  have h2 := hc.2
  exact_mod_cast (by convert h2 : #{k | c k ≠ 0} = 49)

theorem row_sq (hc : IsChallenge c) (a : Fin 256) : ∑ b, negacyclic c a b ^ 2 = 49 := by
  simp_rw [negacyclic_sq]
  rw [← sum_sq_challenge hc]; exact (Equiv.subLeft a).sum_comp fun k => (c k : ℝ) ^ 2

theorem col_sq (hc : IsChallenge c) (b : Fin 256) : ∑ a, negacyclic c a b ^ 2 = 49 := by
  simp_rw [negacyclic_sq]
  rw [← sum_sq_challenge hc]; exact (Equiv.subRight b).sum_comp fun k => (c k : ℝ) ^ 2

theorem negacyclic_cube (hc : IsChallenge c) (a b : Fin 256) :
    negacyclic c a b * negacyclic c a b ^ 2 = negacyclic c a b := by
  rw [negacyclic_sq]
  unfold negacyclic
  rcases hc.1 (a - b) with h | h | h <;> split_ifs <;> simp [h]

theorem negacyclic_ok (hc : IsChallenge c) :
    ((256 : ℕ) : ℝ) * 49 ≤ ∑ a, ∑ b, negacyclic c a b ^ 2 ∧
      ∀ v : Fin 256 → ℝ, ∑ b, (∑ a, negacyclic c a b * v a) ^ 2 ≤ 49 ^ 2 * ∑ a, v a ^ 2 := by
  refine ⟨by simp [row_sq hc], fun v => ?_⟩
  have h : ∀ b, (∑ a, negacyclic c a b * v a) ^ 2 ≤ 49 * ∑ a, negacyclic c a b ^ 2 * v a ^ 2 := fun b => by
    have := sum_mul_sq_le_sq_mul_sq univ (fun a => negacyclic c a b) fun a => negacyclic c a b ^ 2 * v a
    have e : ∀ a, (negacyclic c a b ^ 2 * v a) ^ 2 = negacyclic c a b ^ 2 * v a ^ 2 := fun a => by
      linear_combination (negacyclic c a b * v a ^ 2) * negacyclic_cube hc a b
    simpa only [col_sq hc, ← mul_assoc, negacyclic_cube hc, e] using this
  refine (sum_le_sum fun b _ => h b).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul, row_sq hc, ← mul_sum]; ring

theorem log_le_of_pow {a b : ℝ} {k l : ℕ} (ha : 0 < a) (h : a ^ k ≤ b ^ l) : k * log a ≤ l * log b := by
  rw [← log_pow, ← log_pow]; exact log_le_log (by positivity) h

/-- A line that supports the region of hard pairs at the point `(1.41, 6.3)`. -/
theorem hard_line {ρ₂ ρ₁ : ℝ} (h : Hard ρ₂ ρ₁) : 11 * log 6.3 + 17 * log 1.41 ≤ 11 * log ρ₁ + 17 * log ρ₂ := by
  have h0 : (log 6.3 - log 11.2) * (log ρ₂ - log 1) ≤ (log ρ₁ - log 11.2) * (log 1.41 - log 1) := h 0
  have h1 : (log 3.7 - log 6.3) * (log ρ₂ - log 1.41) ≤ (log ρ₁ - log 6.3) * (log 2 - log 1.41) := h 1
  have a0 := log_le_of_pow (a := 1.41) (b := 11.2 / 6.3) (k := 17) (l := 11) (by norm_num) (by norm_num)
  have a1 := log_le_of_pow (a := 6.3 / 3.7) (b := 2 / 1.41) (k := 11) (l := 17) (by norm_num) (by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at a0
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)] at a1
  have p0 : 0 < log (1.41 : ℝ) := log_pos (by norm_num)
  have p1 : 0 < log 2 - log (1.41 : ℝ) := sub_pos.2 (log_lt_log (by norm_num) (by norm_num))
  rw [log_one] at h0
  push_cast at a0 a1
  by_contra hn
  rw [not_le] at hn
  rcases le_total (log ρ₂) (log 1.41) with h2 | h2
  · nlinarith [mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 h2), mul_pos (sub_pos.2 hn) p0]
  · nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 h2), mul_pos (sub_pos.2 hn) p1]

/-- The weights of ML-DSA-65's polynomials. -/
def weight65 (r : Fin 11) : ℝ := if r.val < 5 then 11 / 140 else 17 / 168

theorem weights65 : Weights (256 : ℕ) 49 weight65 := by
  refine ⟨fun r => ?_, ?_, fun r => ?_⟩
  · unfold weight65; split_ifs <;> norm_num
  · simp [weight65, Fin.sum_univ_succ]; norm_num
  · unfold weight65; split_ifs <;> norm_num

theorem le_prod65 {f : Fin 11 → ℝ} (hf : ∀ r, 0 < f r) {b : ℝ} (hb : 0 < b)
    (h : 28 * log b ≤ 11 / 5 * ∑ r with r.val < 5, log (f r) + 17 / 6 * ∑ r with 5 ≤ r.val, log (f r)) :
    b ≤ ∏ r, f r ^ weight65 r := by
  simp_rw [fun r => rpow_def_of_pos (hf r) (weight65 r)]
  rw [← exp_sum, ← exp_log hb, exp_le_exp]
  simp only [weight65, mul_ite, sum_ite, not_lt, ← sum_mul]
  linarith

theorem discount65 : 0.96465 ≤ discount (256 : ℕ) 49 weight65 := by
  refine le_prod65 (fun r => ?_) (by norm_num) ?_
  · unfold weight65; split_ifs <;> norm_num
  have e1 : ∑ r : Fin 11 with r.val < 5, log (1 - 2 * 49 * weight65 r / (256 : ℕ)) = 5 * log (2483 / 2560) := by
    rw [sum_congr rfl (g := fun _ => log (2483 / 2560)) fun r hr => by
      rw [weight65, if_pos (mem_filter.1 hr).2]; norm_num]
    rw [sum_const, show #{r : Fin 11 | r.val < 5} = 5 by decide]; simp
  have e2 : ∑ r : Fin 11 with 5 ≤ r.val, log (1 - 2 * 49 * weight65 r / (256 : ℕ)) = 6 * log (2953 / 3072) := by
    rw [sum_congr rfl (g := fun _ => log (2953 / 3072)) fun r hr => by
      rw [weight65, if_neg (not_lt.2 (mem_filter.1 hr).2)]; norm_num]
    rw [sum_const, show #{r : Fin 11 | 5 ≤ r.val} = 6 by decide]; simp
  have := log_le_of_pow (a := 0.96465) (b := (2483 / 2560) ^ 11 * (2953 / 3072) ^ 17) (k := 28) (l := 1)
    (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at this
  rw [e1, e2]; push_cast at this; linarith

variable {T : ℕ} {D : Type} {M : Model T 11 256 D}

theorem challengesOk65 (h : Mldsa65 M) : M.ChallengesOk 49 := fun d => by
  obtain ⟨c, hc, e⟩ := h.2.2.2.1 d
  rw [e]; exact negacyclic_ok hc

/-- Hard key parts are wide, with `b₀ = 0.020277`. -/
theorem wide65 (h : Mldsa65 M) : M.Wide 49 weight65 0.020277 := fun j => by
  obtain ⟨-, -, hw, -, hs, hh⟩ := h
  have hs := hs j
  have line := hard_line (hh j)
  rw [log_rpow (prod_pos fun r _ => hs r), log_rpow (prod_pos fun r _ => hs r),
    log_prod fun r _ => (hs r).ne', log_prod fun r _ => (hs r).ne'] at line
  refine le_prod65 (fun r => ?_) (by norm_num) ?_
  · have := hs r
    rw [hw]; unfold weight65 width65; split_ifs <;> positivity
  have e1 : ∑ r : Fin 11 with r.val < 5, log ((256 : ℕ) * 49 * M.spread j r ^ 2 / M.width r ^ 2 / weight65 r) =
      5 * log (256 * 49 / 124000 ^ 2 / (11 / 140)) + 2 * ∑ r with r.val < 5, log (M.spread j r) := by
    rw [sum_congr rfl (g := fun r => log (256 * 49 / 124000 ^ 2 / (11 / 140)) + 2 * log (M.spread j r)) fun r hr => by
      have := hs r
      rw [hw, weight65, width65, if_pos (mem_filter.1 hr).2, if_pos (mem_filter.1 hr).2, ← log_rpow this,
        ← log_mul (by norm_num) (by positivity), rpow_two]
      congr 1; push_cast; ring]
    rw [sum_add_distrib, sum_const, show #{r : Fin 11 | r.val < 5} = 5 by decide, ← mul_sum]; simp
  have e2 : ∑ r : Fin 11 with 5 ≤ r.val, log ((256 : ℕ) * 49 * M.spread j r ^ 2 / M.width r ^ 2 / weight65 r) =
      6 * log (256 * 49 / 24500 ^ 2 / (17 / 168)) + 2 * ∑ r with 5 ≤ r.val, log (M.spread j r) := by
    rw [sum_congr rfl (g := fun r => log (256 * 49 / 24500 ^ 2 / (17 / 168)) + 2 * log (M.spread j r)) fun r hr => by
      have := hs r
      rw [hw, weight65, width65, if_neg (not_lt.2 (mem_filter.1 hr).2), if_neg (not_lt.2 (mem_filter.1 hr).2),
        ← log_rpow this, ← log_mul (by norm_num) (by positivity), rpow_two]
      congr 1; push_cast; ring]
    rw [sum_add_distrib, sum_const, show #{r : Fin 11 | 5 ≤ r.val} = 6 by decide, ← mul_sum]; simp
  have := log_le_of_pow (a := 0.020277 ^ 2) (k := 28) (l := 1) (b := (256 * 49 / 124000 ^ 2 / (11 / 140)) ^ 11 *
    (256 * 49 / 24500 ^ 2 / (17 / 168)) ^ 17 * (6.3 ^ 22 * 1.41 ^ 34)) (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow _ 11, log_pow _ 17, log_pow _ 22, log_pow _ 34] at this
  rw [e1, e2]; push_cast at this; linarith

end LowerBounds.Reject.Gauss
