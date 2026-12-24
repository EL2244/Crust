import HelpedWhiteout.Proof.RowsTests
import HelpedWhiteout.Proof.RowsDraw
import HelpedWhiteout.Proof.RowsEven
import Flurry.Proof.Rows
/-! # The rows meet the premises of the bound -/
noncomputable section
namespace HelpedWhiteout.Rows
open Common Finset Real ShortLived.Draw Common.Ladder

theorem sq_key : spread [1, 5] ^ 2 = 106496 / 25 := by rw [spread_sq]; norm_num [norm2]
variable {N T f m most : ℕ} {C : Finset (Fin N)} {pick : Mat → Vec 6 Fq → ZMod 512 × Fin 16}
theorem fit (h1 : #C ≤ f) (h2 : f < T) (h3 : N ≤ 128) (k : Ok m) : (setting N T f m most C pick).Fit (1 / 2 ^ 77) := by
  obtain ⟨⟨g1, g2, b, w1, -⟩, -⟩ := k
  refine ⟨⟨h1, h2, ?_⟩, ⟨b, le_trans (by norm_num) (Flurry.Rows.wide w1), by positivity⟩,
    pair_ratio (l := [1, 5]) (l' := [1, 5]) (by decide) (by decide), ?_⟩
  · show N < if m ≤ 50 then 2 ^ 18 - 5 else 2 ^ 19 - 1
    split <;> omega
  · rw [piece_eq]; exact pair_ratio g1 g2
theorem keeps (k : Ok m) : Nonces.Keeps (setting N T f m most C pick).row (spread [1, 5]) (spread [1, 5]) 8.9 6 := by
  obtain ⟨⟨-, -, -, w1, w2⟩, ⟨t1, t2, -⟩, -⟩ := k
  have p : 0 < spread [1, 5] := lt_of_lt_of_le two_pos (spread_ge (by decide))
  refine ⟨⟨fun _ => ⟨lt_of_lt_of_le (by norm_num) (Flurry.Rows.wide w1), lt_of_lt_of_le (by norm_num) (Flurry.Rows.wide w2)⟩,
    show (2 : ℝ) ≤ 8.9 by norm_num, show (2 : ℝ) ≤ 6 by norm_num, p, p, ?_, ?_⟩, ?_, ?_⟩
  · show 4 ≤ spread [1, 5] ^ 2 - 8.9 ^ 2
    rw [sq_key]; norm_num
  · show 4 ≤ spread [1, 5] ^ 2 - 6 ^ 2
    rw [sq_key]; norm_num
  · rw [sq_key]; exact (Flurry.Rows.div_lt w1 (by norm_num) t1).trans_eq (by norm_num)
  · rw [sq_key]; exact (Flurry.Rows.div_lt w2 (by norm_num) t2).trans_eq (by norm_num)
theorem room {l : List ℕ} {s : ℕ} (h : 25 * (2 * s ^ 2 + 18) ≤ 4096 * norm2 l) : 2 * (s : ℝ) ^ 2 + 18 ≤ spread l ^ 2 := by
  have h' : (25 * (2 * s ^ 2 + 18) : ℝ) ≤ 4096 * norm2 l := by exact_mod_cast h
  rw [spread_sq]; linarith
theorem even (k : Ok m) : Nonces.Even (setting N T f m most C pick).row (1 / 2 ^ 220) := by
  obtain ⟨-, -, a, b⟩ := k
  refine ⟨by positivity, ?_⟩
  split_ifs at a b
  · exact ⟨2796, 1785, evens_few, by norm_num, by norm_num, room a, room b⟩
  · exact ⟨3959, 1267, evens_many, by norm_num, by norm_num, room a, room b⟩
theorem slack_le_of {a y r : ℝ} (h : y ≤ 2 * π ^ 2 * a ^ 2 / 81) (r0 : 0 < r) (hr : r⁻¹ ≤ exp y) : slack a ≤ 2 * r + 4 * r ^ 4 := by
  have e : exp (-2 * π ^ 2 * a ^ 2 / 81) ≤ r :=
    (exp_le_exp.2 (show _ ≤ -y by linarith)).trans (by rw [exp_neg, inv_le_comm₀ (exp_pos _) r0]; exact hr)
  have := (exp_pos (-2 * π ^ 2 * a ^ 2 / 81)).le
  unfold slack
  dsimp only
  gcongr
theorem exp_ge (n : ℕ) {x : ℝ} (h : 0 ≤ x) : (2.7182818283 : ℝ) ^ n * ∑ i ∈ range 9, x ^ i / i.factorial ≤ exp (n + x) := by
  rw [exp_add, ← mul_one (n : ℝ), exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _) (sum_le_exp_of_nonneg h 9) (by positivity) (by positivity)
theorem splitting_le : Flurry.splitting 8.9 6 ≤ 1.6094 := by
  have pi := Gauss.pi_sq_gt
  have a : slack 8.9 ≤ 2 * 4.2e-9 + 4 * 4.2e-9 ^ 4 := slack_le_of (y := (19 : ℕ) + 0.3) (by push_cast; nlinarith) (by norm_num)
    (le_trans (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num) (exp_ge 19 (by norm_num)))
  have b : slack 6 ≤ 2 * 1.5487e-4 + 4 * 1.5487e-4 ^ 4 := slack_le_of (y := (8 : ℕ) + 0.77297) (by push_cast; nlinarith) (by norm_num)
    (le_trans (by simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num) (exp_ge 8 (by norm_num)))
  refine (exp_le_exp.2 (show _ ≤ (0.4758 : ℝ) by norm_num at a b ⊢; linarith)).trans ?_
  refine (exp_bound' (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
theorem rowsFit : RowsFit := by
  refine ⟨fun N T f m most C pick h1 h2 h3 h4 h5 => ⟨fit h1 h2 h3 (ok h4 h5), keeps (ok h4 h5), even (ok h4 h5)⟩, splitting_le,
    budgets, fun m h4 h5 => ?_⟩
  obtain ⟨⟨-, -, -, -, w2⟩, ⟨-, -, t⟩, -⟩ := ok h4 h5
  have := Flurry.Rows.le_div w2 (by norm_num) t
  rw [sq_key]; push_cast at this
  exact le_trans (by norm_num) this
end HelpedWhiteout.Rows
