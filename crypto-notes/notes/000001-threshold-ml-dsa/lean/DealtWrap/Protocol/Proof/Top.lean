import DealtWrap.Protocol.Proof.Join
import DealtWrap.Protocol.Proof.Counts
import DealtWrap.Main
/-! # The bound on the protocol -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open Gyre.Online (le_one_ne_top wins_le_one)
open scoped ENNReal BigOperators
variable {S : Setting}

theorem slack_real (N : ℕ) : (N : ℝ≥0∞) * δ S N ≠ ⊤ ∧ ((N : ℝ≥0∞) * δ S N).toReal ≤
    N * ((if S.loads then 1 / (q : ℝ) ^ 9 else 1 / (M : ℝ) ^ 11) + 1 / 2 ^ 255) + N ^ 2 / 2 ^ 511 := by
  have t (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n = .ofReal (1 / 2 ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      one_div, ENNReal.inv_pow]
  have p (b n : ℕ) (hb : 0 < b) : ((b : ℝ≥0∞) ^ n)⁻¹ = .ofReal (1 / (b : ℝ) ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, one_div]
  obtain ⟨u, u0, e, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ (if S.loads then ((q : ℝ≥0∞) ^ 9)⁻¹ else ((M : ℝ≥0∞) ^ 11)⁻¹) = .ofReal u ∧
      u = if S.loads then 1 / (q : ℝ) ^ 9 else 1 / (M : ℝ) ^ 11 := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> split_ifs
    exacts [div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _), div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _),
      p _ _ (by norm_num [q]), p _ _ (by norm_num)]
  have h (n : ℕ) : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  have half (n : ℕ) : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 ^ n := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two n.le_succ)
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [δ, guess, e, t, t, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (h _) u0, ← ENNReal.ofReal_mul n0,
    ← ENNReal.ofReal_add (add_nonneg (h _) u0) (mul_nonneg n0 (h _)), ← ENNReal.ofReal_mul n0, ← hu]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg n0 (add_nonneg u0 (h _)))
    (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _))) (ENNReal.ofReal_le_ofReal ?_)⟩
  have a := mul_le_mul_of_nonneg_left (half 255) n0
  have b := mul_le_mul_of_nonneg_left (half 511) (mul_nonneg n0 n0)
  rw [div_eq_mul_one_div ((N : ℝ) ^ 2)]
  generalize (1 : ℝ) / 2 ^ (255 + 1) = x at *; generalize (1 : ℝ) / 2 ^ (511 + 1) = y at *
  generalize (1 : ℝ) / 2 ^ 255 = x' at *; generalize (1 : ℝ) / 2 ^ 511 = y' at *
  nlinarith

theorem reduces_of (st : ∀ (S : Setting) (x : Call S), Answers x) : Reduces := by
  intro S H expandA strong B n m v w
  set N := reads n m
  let bad (rho : Rho) (s : Pair) : ℝ≥0∞ := ind (S.loads ∧ Second (expandA rho) s)
  have main : (mean (unif Rho) fun rho => mean Stock.key fun s => mean (sharing S s) fun p =>
      realVal strong B ⟨H, (rho, expandA rho), s, p⟩) ≤ (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif _) fun p =>
      idealVal strong B ⟨H, (rho, expandA rho), s, p⟩) + N * δ S N + mean (unif Rho) fun rho => mean Stock.key (bad rho) := by
    rw [← mean_add_const, ← mean_add]
    refine mean_mono _ fun rho _ => ?_
    rw [← mean_add_const, ← mean_add]
    refine mean_mono _ fun s hs => ?_
    by_cases b : S.loads ∧ Second (expandA rho) s
    · refine (mean_le_one _ fun p => mean_le_one _ fun r => mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)).trans (le_add_left ?_)
      exact (ind_pos b).ge
    · refine le_add_right ((mean_mono _ fun p hp => realVal_le strong B (st S) w ⟨H, (rho, expandA rho), s, p⟩
        ⟨v, Stock.key_short hs, fun l c => b ⟨l, c⟩, joins v hp⟩).trans_eq ?_)
      rw [mean_add_const]
      exact congrArg (· + _) ((mean_congr _ fun p _ => idealVal_leaked H strong B _ s p).trans ((leaked_uniform v s fun l =>
        idealVal strong B ⟨H, (rho, expandA rho), s, fun i => (l i).getD 0⟩).trans
          (mean_congr _ fun p _ => (idealVal_leaked H strong B _ s p).symm)))
  have fin : (mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif _) fun p =>
      idealVal strong B ⟨H, (rho, expandA rho), s, p⟩) ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => wins_le_one ..
  have last : (mean (unif Rho) fun rho => mean Stock.key (bad rho)).toReal = if S.loads then second expandA else 0 := by
    split_ifs with l
    · simp only [bad, l, true_and, mean_ind]
      rw [mean_unif, second, expect_eq_sum_div_card, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => event_ne_top _ _,
        ENNReal.toReal_natCast, card_univ]
    · simp [bad, l, ind]
  rw [real_eq, ideal_eq, machinery, ← last]
  have := toReal_le_add (ENNReal.add_ne_top.2 ⟨fin, (slack_real N).1⟩) (mean_ne_top _ fun _ => mean_ind_le_one _ _) main
  rw [ENNReal.toReal_add fin (slack_real N).1] at this
  linarith [(slack_real (S := S) N).2]

theorem unforgeable_of (h : Reduces) : Unforgeable := by
  intro S H expandA B n m L v w hL
  have a := Main.unforgeable H expandA S.attempts L _ (counts S H expandA B) hL
  have b := h S H expandA false B n m v w
  have c := h S H expandA true B n m v w
  dsimp only at a ⊢
  exact ⟨by linarith [a.1], by linarith [a.2]⟩
end DealtWrap.Protocol
