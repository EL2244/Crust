import Freshet.Proof.Core.Guess.Coll
/-! # The bound for a win that reuses slot `n`'s unanswered binding

The chain: a win that reuses slot `n` is a win of the blanked game (`pr_reuse_le`, `pr_gameN_calls`); that is at most a
win that reuses no binding of the simulating adversary with the signer's point, plus a shared message and salt
(`pr_gameN_le`, `collB_le`); the chain for no reused binding applies to that adversary, which makes two more calls of `H`
(`chance_noReuse_le`, `advN_calls`); the image of a nonce costs `1 + e` and `δ` (`chance_real_le`); and with a uniform
point the reduction is the reduction that guesses `n` (`chance_unif_le`). -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal

/-- The bad terms of the guessed slot fit in the budget of `small`. -/
theorem guess_budget (c N Q P : ℝ) (hc : 1 ≤ c) (hN : 25 ≤ N) (hQ : 0 < Q) (hP : 100 ≤ P) :
    3 * c * (N + 2) / Q + (11 * c * (N + 2) / Q + (N + 2) ^ 2 / (Q * P)) + 4 * c / (Q * P) + c / Q ≤
      (16 * c * N + N ^ 2 / P) / Q := by
  have hP0 : 0 < P := by linarith
  have key : 4 * N + 4 + 4 * c ≤ c * (2 * N - 29) * P := by
    have h1 : 0 ≤ 2 * N - 29 := by linarith
    have h2 : c * (2 * N - 29) * 100 ≤ c * (2 * N - 29) * P :=
      mul_le_mul_of_nonneg_left hP (mul_nonneg (by linarith) h1)
    nlinarith
  have e : (16 * c * N + N ^ 2 / P) / Q - (3 * c * (N + 2) / Q + (11 * c * (N + 2) / Q + (N + 2) ^ 2 / (Q * P)) +
      4 * c / (Q * P) + c / Q) = (c * (2 * N - 29) * P - (4 * N + 4 + 4 * c)) / (Q * P) := by
    field_simp
    ring
  have : 0 ≤ (c * (2 * N - 29) * P - (4 * N + 4 + 4 * c)) / (Q * P) :=
    div_nonneg (by linarith) (le_of_lt (mul_pos hQ hP0))
  linarith

/-- **The bound for a win that reuses slot `n`'s unanswered binding**, from the bounds on the bad states. -/
theorem guessBound_of (hD : BadDBound) (hB : BadBBound) : GuessBound := by
  intro S W eS μ e δ fit he hnear hδ 𝒜 q o₀ hq n hn
  set 𝒜r := advN S n 𝒜 (realD S) with h𝒜r
  have hq2 : ∀ a, (𝒜r a).Calls Move.isHash (q + 2) := advN_calls n 𝒜 (realD S) hq
  have h1 := pr_reuse_le n 𝒜
  have h2 := pr_gameN_calls n 𝒜
  have h3 := pr_gameN_le n 𝒜 hn
  have h4 := chance_noReuse_le o₀ 𝒜r
  have h5 := chance_real_le n o₀ 𝒜 he hnear hδ
  have h6 := chance_unif_le n o₀ 𝒜 hn
  have h7 := Counts.short_le W eS μ fit o₀ (some n) 𝒜 hq
  have hc1 : (1 : ℝ) ≤ S.cap := by exact_mod_cast (show 1 ≤ S.cap by omega)
  have hob := overBudget_nonneg (S := S)
  have hD' := hD S o₀ 𝒜r (q + 2) hq2
  have hB' := hB S o₀ 𝒜r (q + 2) hq2
  have hp384 : (0 : ℝ) < 2 ^ 384 := pow_pos (by norm_num) _
  have hp512 : (0 : ℝ) < 2 ^ 512 := pow_pos (by norm_num) _
  have hqn : (0 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) + 9 * S.cap + 16 := by positivity
  have h8 := ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg (by positivity) hqn) hp384.le) hD'
  have h9 := ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg hob (div_nonneg (mul_nonneg (by positivity) hqn)
    hp384.le)) (div_nonneg (sq_nonneg _) hp512.le)) hB'
  have h10 : (collB n 𝒜).toReal ≤ S.cap / 2 ^ 384 := by
    have hle : collB n 𝒜 ≤ (S.cap : ℝ≥0∞) / 2 ^ 384 :=
      (collB_le n 𝒜).trans (ENNReal.div_le_div_right (by exact_mod_cast Nat.sub_le _ _) _)
    have := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) hle
    rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at this
  set N : ℝ := q + 9 * S.cap + 16 with hN
  have hN25 : 25 ≤ N := by rw [hN]; have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith
  have e2 : ((q + 2 : ℕ) : ℝ) + 9 * S.cap + 16 = N + 2 := by rw [hN]; push_cast; ring
  rw [e2] at h8 h9
  have hP : (2 : ℝ) ^ 512 = 2 ^ 384 * 2 ^ 128 := by rw [← pow_add]
  rw [hP] at h4 h9
  have hsmall : small S q = (16 * S.cap * N + N ^ 2 / 2 ^ 128) / 2 ^ 384 := by
    unfold small; rw [hN]
  have hbud := guess_budget S.cap N (2 ^ 384) (2 ^ 128) hc1 hN25 (by positivity) (by norm_num)
  have he1 : (0 : ℝ) ≤ 1 + e := by linarith
  have h67 : ShortLived.chance S (embed o₀ (advN S n 𝒜 (unifD S))) ≤ shortBound S W eS μ q (embedAt o₀ n 𝒜) :=
    h6.trans h7
  have h567 := mul_le_mul_of_nonneg_left h67 he1
  rw [hsmall]
  calc Pr (gameE S (reuseAt n) 𝒜) ≤ Pr (gameN S n false 𝒜) := h1.trans (le_of_eq h2)
    _ ≤ Pr (gameE S noReuse 𝒜r) + (collB n 𝒜).toReal := h3
    _ ≤ _ := by linarith
end Freshet.Core.Guess
