import Common.Regularity.Proof.Plan
import Common.Regularity.Proof.NumPower

/-! # The sums of powers of the finer envelope

Beyond a computed head, the finer envelope is at most 11/n up to 1,000 and at most 33/n from there on. -/

noncomputable section
namespace Common.Regularity.Fine
open Classical Finset Real _root_.Common.Regularity.Num

theorem phiF_nonneg (n : ℕ) : 0 ≤ phiF n := by
  unfold phiF
  split_ifs with h
  · interval_cases n <;> norm_num
  · positivity
  · positivity

theorem phiF_le_mid {n : ℕ} (h0 : 10 < n) (h1 : n ≤ 1000) : phiF n ≤ 11 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (n : ℝ) ≤ 1000 := by exact_mod_cast h1
  rw [phiF, if_neg (by omega), if_pos (by omega), le_div_iff₀ n0, add_mul, div_mul_cancel₀ _ n0.ne']
  linarith

theorem phiF_le_div {n : ℕ} (hn : 0 < n) : phiF n ≤ 33 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold phiF
  split_ifs with h0 h1
  · interval_cases n <;> norm_num
  · have n1 : (n : ℝ) ≤ 16384 := by exact_mod_cast h1
    rw [le_div_iff₀ n0, add_mul, div_mul_cancel₀ _ n0.ne']
    linarith
  · exact le_rfl

/-- From a size r between 11 and 8,000 on, the finer envelope is at most its value at r. -/
theorem phiF_le_from {r n : ℕ} (h0 : 10 < r) (h1 : r ≤ 8000) (h : r ≤ n) : phiF n ≤ 10.19 / r + 0.00076 := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have r1 : (r : ℝ) ≤ 8000 := by exact_mod_cast h1
  have hn : (r : ℝ) ≤ n := by exact_mod_cast h
  rw [phiF, if_neg (by omega)]
  split_ifs with h2
  · gcongr
  · have n1 : (16384 : ℝ) ≤ n := by exact_mod_cast (by omega : 16384 ≤ n)
    have a : (33 : ℝ) / n ≤ 33 / 16384 := by gcongr
    have b : (10.19 : ℝ) / 8000 ≤ 10.19 / r := by gcongr
    norm_num at a b ⊢
    linarith

theorem powerF_le (m : ℕ) : power psiF (m + 2) ≤ 1 + 2 * (∑ n ∈ Ioc 0 16, phiF n ^ (m + 2) +
    (11 / (16 : ℕ)) ^ m * 11 ^ 2 / (16 : ℕ) + (33 / (1000 : ℕ)) ^ m * 33 ^ 2 / (1000 : ℕ)) := by
  refine (sum_size_le q (fun n => phiF n ^ (m + 2)) fun n => pow_nonneg (phiF_nonneg n) _).trans ?_
  rw [show q / 2 = 4190208 from rfl, show phiF 0 = 1 by simp [phiF], one_pow,
    ← sum_Ioc_consecutive _ (Nat.zero_le 1000) (show 1000 ≤ 4190208 by norm_num),
    ← sum_Ioc_consecutive _ (Nat.zero_le 16) (show 16 ≤ 1000 by norm_num)]
  gcongr
  · refine le_trans (sum_le_sum fun n hn => ?_) (tail_le (by norm_num) (by norm_num) (show 16 ≤ 1000 by norm_num) m)
    exact pow_le_pow_left₀ (phiF_nonneg n) (phiF_le_mid (by have := (mem_Ioc.1 hn).1; omega) (mem_Ioc.1 hn).2) _
  · refine le_trans (sum_le_sum fun n hn => ?_)
      (tail_le (by norm_num) (by norm_num) (show 1000 ≤ 4190208 by norm_num) m)
    exact pow_le_pow_left₀ (phiF_nonneg n) (phiF_le_div (by have := (mem_Ioc.1 hn).1; omega)) _

theorem powersF : (power psiF 128 ≤ 4.1 ∧ power psiF 85 ≤ 5 ∧ power psiF 64 ≤ 5.8) ∧
    (power psiF 32 ≤ 8.5 ∧ power psiF 8 ≤ 19 ∧ power psiF 2 ≤ 64) ∧ power psiF 1 ≤ 1123 := by
  refine ⟨⟨(powerF_le 126).trans ?_, (powerF_le 83).trans ?_, (powerF_le 62).trans ?_⟩,
    ⟨(powerF_le 30).trans ?_, (powerF_le 6).trans ?_, (powerF_le 0).trans ?_⟩,
    (power_one_le (by simp [phiF]) phiF_nonneg (by norm_num) fun _ => phiF_le_div).trans (by norm_num)⟩
  all_goals
    simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, phiF]
    norm_num

theorem powersY : (power psiY 128 ≤ 1.1 ∧ power psiY 85 ≤ 1.3 ∧ power psiY 64 ≤ 1.5) ∧
    (power psiY 32 ≤ 2.4 ∧ power psiY 8 ≤ 19 ∧ power psiY 2 ≤ 64) ∧ power psiY 1 ≤ 409 := by
  refine ⟨⟨powers.1.1, (powerY_le 83).trans ?_, (powerY_le 62).trans ?_⟩,
    ⟨(powerY_le 30).trans ?_, (powerY_le 6).trans ?_, powers.2.2.1.1⟩,
    (power_one_le (by simp [phiY]) (fun n => (phiY_range n).1) (by norm_num) fun _ => phiY_le).trans (by norm_num)⟩
  all_goals
    simp only [sum_Ioc_succ_top (Nat.zero_le _), Ioc_self, sum_empty, phiY]
    norm_num

end Common.Regularity.Fine
