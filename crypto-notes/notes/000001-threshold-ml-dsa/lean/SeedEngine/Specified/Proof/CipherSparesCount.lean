import SeedEngine.Specified.Statement.Cipher
/-! Few strings are refused. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
namespace Spares

theorem lead_cons (M : ℕ) {b n : ℕ} (a : Fin (2 ^ b)) (x : Fin n → Fin (2 ^ b)) :
    lead M (Fin.cons a x : Fin (n + 1) → Fin (2 ^ b)) = if M ≤ a.val then lead M x + 1 else 0 := by
  rw [lead, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs with h
  · rw [List.takeWhile_cons_of_pos (by simpa using h)]; rfl
  · rw [List.takeWhile_cons_of_neg (by simpa using h)]; rfl

theorem card_good {M N : ℕ} (h : M ≤ N) : #{a : Fin N | ¬ M ≤ a.val} = M := by
  simp only [not_le]
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- The sum of three to the number of refusals, over the strings of one value. -/
theorem sum_lead {M b : ℕ} (h : M ≤ 2 ^ b) {c : ℝ} (one : 1 ≤ c) (hc : 3 * (1 - (M : ℝ) / 2 ^ b) * c + M / 2 ^ b ≤ c) (n : ℕ) :
    ∑ x : Fin n → Fin (2 ^ b), (3 : ℝ) ^ lead M x ≤ c * (2 ^ b) ^ n := by
  induction n with
  | zero => simpa [lead] using one
  | succ n ih =>
    have g := card_good h
    have a := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ b)))) fun a => M ≤ a.val
    rw [g, card_univ, Fintype.card_fin] at a
    have a' : (#{a : Fin (2 ^ b) | M ≤ a.val} : ℝ) = 2 ^ b - M := by rw [eq_sub_iff_add_eq]; exact_mod_cast a
    have pos : (0 : ℝ) < 2 ^ b := by positivity
    have low : (0 : ℝ) ≤ 2 ^ b - M := a' ▸ Nat.cast_nonneg _
    rw [← (Fin.consEquiv fun _ => Fin (2 ^ b)).sum_comp, Fintype.sum_prod_type]
    calc _ ≤ ∑ a : Fin (2 ^ b), if M ≤ a.val then 3 * (c * (2 ^ b) ^ n) else ((2 : ℝ) ^ b) ^ n := by
          refine sum_le_sum fun a _ => ?_
          simp only [show ∀ y, Fin.consEquiv (fun _ => Fin (2 ^ b)) (a, y) = Fin.cons a y from fun _ => rfl, lead_cons]
          split_ifs
          · simp only [pow_succ', ← mul_sum]; linarith
          · simp
      _ = (2 ^ b - M) * (3 * (c * (2 ^ b) ^ n)) + M * ((2 : ℝ) ^ b) ^ n := by
          rw [sum_ite, sum_const, sum_const, g, nsmul_eq_mul, nsmul_eq_mul, a']
      _ = (3 * (1 - (M : ℝ) / 2 ^ b) * c + M / 2 ^ b) * (2 ^ b) ^ (n + 1) := by field_simp; ring
      _ ≤ _ := by gcongr

theorem log_three : (64 : ℝ) / 61 ≤ Real.log 3 := by
  have a := Real.log_two_gt_d9
  have b := Real.one_sub_inv_le_log_of_pos (x := 9 / 8) (by norm_num)
  have c : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow,
      Real.log_pow]
    norm_num
  norm_num at a b
  linarith

theorem sum_lead_exp {M b : ℕ} (h : M ≤ 2 ^ b) (hρ : 1 - (M : ℝ) / 2 ^ b ≤ 1 / 64) (n : ℕ) :
    ∑ x : Fin n → Fin (2 ^ b), (3 : ℝ) ^ lead M x ≤ Real.exp (2 * (1 - (M : ℝ) / 2 ^ b) * Real.log 3) * (2 ^ b) ^ n := by
  have low : 0 ≤ 1 - (M : ℝ) / 2 ^ b := sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast h))
  refine (sum_lead h (c := 1 + 128 / 61 * (1 - (M : ℝ) / 2 ^ b)) (by linarith) ?_ n).trans ?_
  · generalize (M : ℝ) / 2 ^ b = u at *
    nlinarith [mul_nonneg low (sub_nonneg.2 hρ)]
  · gcongr
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left log_three low]
end Spares
open Spares

set_option exponentiation.threshold 500 in
theorem refusals : Refusals := by
  intro ι _ M b n h
  set μ : ℝ := ∑ i, (1 - (M i : ℝ) / 2 ^ b i) with hμ
  set L := Real.log 3
  have pow (k : ℕ) : Real.exp (k * L) = 3 ^ k := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have pos : 0 < L := Real.log_pos (by norm_num)
  have total : ∑ x : (i : ι) → Fin (n i) → Fin (2 ^ b i), ∏ i, (3 : ℝ) ^ lead (M i) (x i) ≤
      Real.exp (2 * μ * L) * Fintype.card ((i : ι) → Fin (n i) → Fin (2 ^ b i)) := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i (y : Fin (n i) → Fin (2 ^ b i)) => (3 : ℝ) ^ lead (M i) y]
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => sum_lead_exp (h i).1 (h i).2 (n i)).trans (le_of_eq ?_)
    rw [prod_mul_distrib, ← Real.exp_sum, hμ, mul_sum, sum_mul, Fintype.card_pi]
    simp [L]
  have markov : (#{x : (i : ι) → Fin (n i) → Fin (2 ^ b i) | 2 * μ + 256 < ∑ i, (lead (M i) (x i) : ℝ)} : ℝ) * (Real.exp (2 * μ * L) * 3 ^ 256) ≤
      ∑ x : (i : ι) → Fin (n i) → Fin (2 ^ b i), ∏ i, (3 : ℝ) ^ lead (M i) (x i) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun x hx => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    rw [prod_pow_eq_pow_sum, ← pow, ← pow, ← Real.exp_add, Real.exp_le_exp, ← add_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (mem_filter.1 hx).2.le pos.le
  have k := markov.trans total
  rw [mul_left_comm, mul_le_mul_iff_right₀ (Real.exp_pos _)] at k
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)) k

end SeedEngine.Specified.Proof
