import MomentMatching.Near.Main
/-! # The slope at the shifts of the pages -/
namespace MomentMatching.Witness
open MomentMatching Proof.Hermite

theorem He_values (x : ℝ) : He 6 x = x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 ∧
    He 10 x = x ^ 10 - 45 * x ^ 8 + 630 * x ^ 6 - 3150 * x ^ 4 + 4725 * x ^ 2 - 945 := by
  have a2 := He_succ_succ 0 x
  have a3 := He_succ_succ 1 x
  have a4 := He_succ_succ 2 x
  have a5 := He_succ_succ 3 x
  have a6 := He_succ_succ 4 x
  have a7 := He_succ_succ 5 x
  have a8 := He_succ_succ 6 x
  have a9 := He_succ_succ 7 x
  have a10 := He_succ_succ 8 x
  norm_num [He_zero, He_one] at a2 a3 a4 a5 a6 a7 a8 a9 a10
  rw [a10, a9, a8, a7, a6, a5, a4, a3, a2]
  constructor <;> ring

theorem root {j : ℕ} {a b : ℝ} (h : a ≤ b) (ha : He j a ≤ 0) (hb : 0 ≤ He j b) : ∃ x, a ≤ x ∧ x ≤ b ∧ He j x = 0 := by
  have c : Continuous (He j) := by
    rw [show He j = fun x => (Hp j).eval x from funext (He_eq_eval j)]
    exact (Hp j).continuous
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc h c.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx.1, hx.2, e⟩

theorem root_six : ∃ x, 3.3242 ≤ x ∧ x ≤ 3.3243 ∧ He 6 x = 0 :=
  root (by norm_num) (by rw [(He_values _).1]; norm_num) (by rw [(He_values _).1]; norm_num)

theorem root_ten : ∃ x, 4.8594 ≤ x ∧ x ≤ 4.8595 ∧ He 10 x = 0 :=
  root (by norm_num) (by rw [(He_values _).2]; norm_num) (by rw [(He_values _).2]; norm_num)

theorem bend_le {j : ℕ} {x B x' B' : ℝ} (x0 : 0 ≤ x) (B0 : 0 ≤ B) (hx : x ≤ x') (hB : B ≤ B')
    (h : x' * B' + B' ^ 2 / 2 < 1) : bend j x B ≤ (1 / (1 - (x' * B' + B' ^ 2 / 2)) * (1 + B' ^ 2) ^ j - 1) / 6 := by
  have x1 := x0.trans hx
  have B1 := B0.trans hB
  have e : Real.exp (x * B + B ^ 2 / 2) ≤ 1 / (1 - (x' * B' + B' ^ 2 / 2)) :=
    (Real.exp_le_exp.2 (by gcongr)).trans (Real.exp_bound_div_one_sub_of_interval (by positivity) h)
  have p : 0 ≤ 1 / (1 - (x' * B' + B' ^ 2 / 2)) := (Real.exp_pos _).le.trans e
  unfold bend
  gcongr

theorem slope_of {j : ℕ} {x B s ε δ : ℝ} (ψ : Rule) (hx : He j x = 0) (hp : 0 < pr ψ.ψ) (B0 : 0 ≤ B)
    (hs : s ≤ x - bend j x B * B) (hε : miss j B ψ.ψ ≤ ε) (hδ : 3 ^ j / 2 * ε ≤ δ) (δ1 : δ ≤ 1) :
    (1 - δ) * Real.exp (s * B) ≤ 1 / pr ψ.ψ := by
  refine le_trans ?_ (nearSlope j x B ψ hx hp)
  have a : 3 ^ j / 2 * miss j B ψ.ψ ≤ δ := le_trans (by gcongr) hδ
  have b : s * B ≤ x * B - bend j x B * B ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hs B0]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 b) (Real.exp_pos _).le (by linarith)

/-- A rule whose first ten coefficients have a length of at most `2^-30` keeps the slope 3.31 for shifts up to `1/10`, and 3.323 up to
`1/40`. One whose first eighteen have a length of at most `2^-60` keeps the slope 4.858 up to `1/40`. -/
theorem slopes (B : ℝ) (ψ : Rule) (B0 : 0 ≤ B) (hp : 0 < pr ψ.ψ) :
    (B ≤ 1 / 10 → miss 6 B ψ.ψ ≤ 1 / 2 ^ 30 → (1 - 1 / 2 ^ 21) * Real.exp (3.31 * B) ≤ 1 / pr ψ.ψ) ∧
    (B ≤ 1 / 40 → miss 6 B ψ.ψ ≤ 1 / 2 ^ 30 → (1 - 1 / 2 ^ 21) * Real.exp (3.323 * B) ≤ 1 / pr ψ.ψ) ∧
    (B ≤ 1 / 40 → miss 10 B ψ.ψ ≤ 1 / 2 ^ 60 → (1 - 1 / 2 ^ 45) * Real.exp (4.858 * B) ≤ 1 / pr ψ.ψ) := by
  refine ⟨fun B1 h => ?_, fun B1 h => ?_, fun B1 h => ?_⟩
  · obtain ⟨x, a, b, e⟩ := root_six
    have k : bend 6 x B ≤ 0.11 := (bend_le (by linarith) B0 b B1 (by norm_num)).trans (by norm_num)
    exact slope_of ψ e hp B0 (by nlinarith) h (by norm_num) (by norm_num)
  · obtain ⟨x, a, b, e⟩ := root_six
    have k : bend 6 x B ≤ 0.02 := (bend_le (by linarith) B0 b B1 (by norm_num)).trans (by norm_num)
    exact slope_of ψ e hp B0 (by nlinarith) h (by norm_num) (by norm_num)
  · obtain ⟨x, a, b, e⟩ := root_ten
    have k : bend 10 x B ≤ 0.03 := (bend_le (by linarith) B0 b B1 (by norm_num)).trans (by norm_num)
    exact slope_of ψ e hp B0 (by nlinarith) h (by norm_num) (by norm_num)

end MomentMatching.Witness
