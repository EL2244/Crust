import Flurry.Statement.Rows
import ShortLived.Proof.Rows
/-! # The rows meet the premises of the bound -/
noncomputable section
open Common
namespace Flurry.Rows
open Finset Real ShortLived ShortLived.Draw Common.Ladder

theorem entry_mem (D : ℕ) : entry D ∈ table := by
  unfold entry
  cases h : table.find? fun e => decide (D ≤ e.most) with
  | none => exact List.getLast_mem (l := table) (by decide)
  | some e => exact List.mem_of_find?_eq_some h
/-- The tests on integers that each row passes. -/
def Entry.Ok (e : Entry) : Prop := Good e.y1 5 ∧ Good e.y2 4 ∧ 11 ≤ e.b ∧ e.b ≤ 23 ∧ 100 ≤ norm2 e.y1 ∧ 100 ≤ norm2 e.y2 ∧
  e.small ≤ e.large ∧ 25 * 5120000 * e.large + 100 * 7567 < 7567 * 4096 * norm2 e.y1 ∧
  25 * 73728 * e.large + 100 * 2003 < 2003 * 4096 * norm2 e.y2 ∧
  25 * 1843200 * e.small + 100 * 31643 < 31643 * 4096 * norm2 e.y2
instance (e : Entry) : Decidable e.Ok := by unfold Entry.Ok; infer_instance
theorem table_ok : ∀ e ∈ table, e.Ok := by decide +kernel
theorem wide {l : List ℕ} (h : 100 ≤ norm2 l) : 128 ≤ spread l := by
  rw [spread_eq]
  have : (10 : ℝ) ≤ √(norm2 l) := le_sqrt_of_sq_le (by exact_mod_cast h)
  linarith
theorem piece_wide : 64 ≤ spread [1, 7] := by
  rw [spread_eq]
  have : (7 : ℝ) ≤ √(norm2 [1, 7]) := le_sqrt_of_sq_le (by norm_num [norm2])
  linarith
theorem sq_piece : spread [1, 7] ^ 2 = 8192 ∧ spread [1, 3] ^ 2 = 8192 / 5 := by
  constructor <;> rw [spread_sq] <;> norm_num [norm2]
theorem div_lt {l : List ℕ} {B u v : ℕ} (hl : 100 ≤ norm2 l) (hv : 0 < v) (h : 25 * v * B + 100 * u < u * 4096 * norm2 l) :
    (B : ℝ) / (spread l ^ 2 - 4) < u / v := by
  have h' : (25 * v * B + 100 * u : ℝ) < u * 4096 * norm2 l := by exact_mod_cast h
  have hl' : (100 : ℝ) ≤ norm2 l := by exact_mod_cast hl
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [spread_sq, div_lt_div_iff₀ (by linarith) hv']; linarith
theorem fit (large N T U) (C : Finset (Fin N)) (h1 : #C < T) (h2 : T ≤ N) (h3 : N < q) :
    (setting large N T U C).Fit (1 / 2 ^ 77) := by
  refine ⟨⟨h1, h2, h3⟩, fun D => ?_, ⟨by positivity, show 0 < 640 by norm_num⟩, fun x => ?_, fun D x => ?_,
    show 64 ≤ spread [1, 7] from piece_wide⟩
  · obtain ⟨-, -, b1, b2, w1, w2, -⟩ := table_ok _ (entry_mem D)
    exact ⟨b1, b2, wide w1, wide w2⟩
  · have e : (setting large N T U C).piece = pair [1, 7] [1, 3] ∧ (setting large N T U C).π1 = spread [1, 7] ∧
        (setting large N T U C).π2 = spread [1, 3] := by simp only [setting, and_self]
    rw [e.1, e.2.1, e.2.2]; exact of_good (by decide) (by decide) x
  · obtain ⟨g1, g2, -⟩ := table_ok _ (entry_mem D)
    have n : ((setting large N T U C).row D).nonce = pair (entry D).y1 (entry D).y2 := by simp only [setting, row]
    have e : ((setting large N T U C).row D).wide 1 = gauss₂ (spread (entry D).y1) (spread (entry D).y2) := by
      simp only [setting, row, Row.wide, Nat.cast_one, sqrt_one, mul_one]
    rw [e, n]; exact of_good g1 g2 x
theorem keeps (large N T U) (C : Finset (Fin N)) : (setting large N T U C).Keeps 25 (if large then 6 else 7.5) := by
  have p1 : 2 ≤ spread [1, 7] := spread_ge (by decide)
  have p2 : 2 ≤ spread [1, 3] := spread_ge (by decide)
  refine ⟨⟨fun D => ?_, by norm_num [Setting.machine], ?_, lt_of_lt_of_le two_pos p1, lt_of_lt_of_le two_pos p2, ?_, ?_⟩,
    fun D => ?_⟩
  · obtain ⟨-, -, -, -, w1, w2, -⟩ := table_ok _ (entry_mem D)
    exact ⟨lt_of_lt_of_le (by norm_num) (wide w1), lt_of_lt_of_le (by norm_num) (wide w2)⟩
  · show (2 : ℝ) ≤ if large then 6 else 7.5
    split <;> norm_num
  · show 4 ≤ spread [1, 7] ^ 2 - 25 ^ 2
    rw [sq_piece.1]; norm_num
  · show 4 ≤ spread [1, 3] ^ 2 - (if large then 6 else 7.5) ^ 2
    rw [sq_piece.2]; split <;> norm_num
  · obtain ⟨-, -, -, -, w1, w2, le, t1, t2, t3⟩ := table_ok _ (entry_mem D)
    show ((if large then (entry D).large else (entry D).small : ℕ) : ℝ) / (spread (entry D).y1 ^ 2 - 4) <
        1 / 25 ^ 2 - 1 / spread [1, 7] ^ 2 ∧
      ((if large then (entry D).large else (entry D).small : ℕ) : ℝ) / (spread (entry D).y2 ^ 2 - 4) <
        1 / (if large then 6 else 7.5) ^ 2 - 1 / spread [1, 3] ^ 2
    rw [sq_piece.1, sq_piece.2]
    cases large
    · exact ⟨(div_lt (u := 7567) (v := 5120000) w1 (by norm_num) (by simp only [Bool.false_eq_true, if_false]; omega)).trans_eq
        (by norm_num), (div_lt w2 (by norm_num) t3).trans_eq (by norm_num)⟩
    · exact ⟨(div_lt w1 (by norm_num) t1).trans_eq (by norm_num), (div_lt w2 (by norm_num) t2).trans_eq (by norm_num)⟩
theorem table_wide : ∀ e ∈ table, 25 * 9695 ^ 2 ≤ 4096 * norm2 e.y1 ∧ 5226 ^ 2 ≤ 4096 * norm2 e.y2 := by decide +kernel
theorem wides (large N T U) (C : Finset (Fin N)) : (setting large N T U C).Wide := fun D => by
  obtain ⟨a, b⟩ := table_wide _ (entry_mem D)
  have a' : (25 * 9695 ^ 2 : ℝ) ≤ 4096 * norm2 (entry D).y1 := by exact_mod_cast a
  have b' : (5226 ^ 2 : ℝ) ≤ 4096 * norm2 (entry D).y2 := by exact_mod_cast b
  have p (l : List ℕ) : 0 ≤ spread l := by rw [spread_eq]; positivity
  show 9695 ≤ spread (entry D).y1 ∧ 1045.2 ≤ spread (entry D).y2
  exact ⟨(abs_le_of_sq_le_sq' (by rw [spread_sq]; linarith) (p _)).2, (abs_le_of_sq_le_sq' (by rw [spread_sq]; linarith) (p _)).2⟩
theorem slack_first : slack 25 ≤ 3 / 10 ^ 12 := by
  refine (slack_le_mul (by norm_num)).trans ?_
  have h : exp (-2 * π ^ 2 * 25 ^ 2 / 81) ≤ exp (-13.7) * exp (-13.7) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [Gauss.pi_sq_gt])
  have e := ShortLived.Rows.exp_edge
  nlinarith [exp_pos (-13.7), mul_le_mul e e (exp_pos _).le (by norm_num)]
theorem slack_six : slack 6 ≤ 3.116 / 10 ^ 4 := by
  refine (slack_le_mul le_rfl).trans ?_
  have h1 : (2.7182818283 : ℝ) ^ 8 ≤ exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
  have h2 := sum_le_exp_of_nonneg (x := 0.7729) (by norm_num) 7
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h2
  have h3 : exp (-8.7729) ≤ 1.55 / 10 ^ 4 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), show exp 8.7729 = exp 8 * exp 0.7729 by rw [← exp_add]; norm_num]
    refine le_trans ?_ (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
    norm_num
  have h : exp (-2 * π ^ 2 * 6 ^ 2 / 81) ≤ exp (-8.7729) := exp_le_exp.2 (by nlinarith [Gauss.pi_sq_gt])
  linarith
theorem rowsFit : RowsFit := by
  refine ⟨fun large N T U C h1 h2 h3 => ⟨fit large N T U C h1 h2 h3, keeps large N T U C, wides large N T U C⟩, ?_, ?_, fun v hv => ?_⟩
  · refine (exp_le_exp.2 (show _ ≤ (0.479 : ℝ) by linarith [slack_first, slack_six])).trans ?_
    refine (exp_bound' (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine (exp_le_exp.2 (show _ ≤ (0.0035 : ℝ) by linarith [slack_first, ShortLived.Rows.slack_part2 le_rfl])).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  · have hv' : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hv
    refine (exp_le_exp.2 (show _ ≤ (1 / 2 ^ 35 : ℝ) by rw [div_le_iff₀ (by positivity)]; linarith)).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
theorem table_tight : ∀ e ∈ table, 100 ≤ norm2 e.y2 ∧ 20026995 * 4096 * norm2 e.y2 ≤ 25 * 742203392 * e.large + 100 * 20026995 ∧
    19310 * 4096 * norm2 e.y2 ≤ 25 * 1131008 * e.small + 100 * 19310 := by decide +kernel
theorem le_div {l : List ℕ} {B u v : ℕ} (hl : 100 ≤ norm2 l) (hv : 0 < v) (h : u * 4096 * norm2 l ≤ 25 * v * B + 100 * u) :
    (u / v : ℝ) ≤ B / (spread l ^ 2 - 4) := by
  have h' : (u * 4096 * norm2 l : ℝ) ≤ 25 * v * B + 100 * u := by exact_mod_cast h
  have hl' : (100 : ℝ) ≤ norm2 l := by exact_mod_cast hl
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [spread_sq, div_le_div_iff₀ hv' (by linarith)]; linarith
theorem rowsTight : RowsTight := by
  intro large D
  obtain ⟨w, t1, t2⟩ := table_tight _ (entry_mem D)
  rw [sq_piece.2]
  cases large
  · exact le_trans (by norm_num) (le_div w (by norm_num) t2)
  · exact le_trans (by norm_num) (le_div w (by norm_num) t1)
end Flurry.Rows
