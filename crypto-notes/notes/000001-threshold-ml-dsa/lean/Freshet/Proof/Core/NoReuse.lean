import Freshet.Proof.Core.Split
import Freshet.Proof.Core.Counts
/-! # The bound for a win with no reused binding

With the bounds on the bad states of the two games, the chain gives the bound of `ShortLived` for the reduction, plus the
chance that the challenges exceed the budget, plus the small terms. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem overBudget_nonneg : 0 ≤ overBudget S := by unfold overBudget; exact ENNReal.toReal_nonneg

/-- **No reused binding.** Given the bounds on the bad states, a win that reuses no binding is at most the bound of
`ShortLived` for `embed`, plus `overBudget`, plus the small terms. -/
theorem noReuse_le (W : Widths) (eS μ : ℝ) (fit : S.Fit W eS μ) (𝒜 : Adversary S) (q : ℕ) (o₀ : S.Off)
    (hq : ∀ a, (𝒜 a).Calls Move.isHash q)
    (hD : badD o₀ 𝒜 ≤ ENNReal.ofReal (3 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384))
    (hB : badB o₀ 𝒜 ≤ ENNReal.ofReal (overBudget S + 11 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 +
      (q + 9 * S.cap + 16) ^ 2 / 2 ^ 512)) :
    Pr (gameE S noReuse 𝒜) ≤ shortBound S W eS μ q (embed o₀ 𝒜) + overBudget S + small S q := by
  set N : ℝ := q + 9 * S.cap + 16 with hN
  have hN16 : (16 : ℝ) ≤ N := by rw [hN]; have : (0 : ℝ) ≤ q + 9 * S.cap := by positivity
                                 linarith
  have hc : (0 : ℝ) ≤ S.cap := by positivity
  have h1 := chance_noReuse_le o₀ 𝒜
  have h2 : ShortLived.chance S (embed o₀ 𝒜) ≤ shortBound S W eS μ q (embed o₀ 𝒜) := Counts.short_le W eS μ fit o₀ none 𝒜 hq
  have h3 : (badD o₀ 𝒜).toReal ≤ 3 * S.cap * N / 2 ^ 384 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hD
  have h4 : (badB o₀ 𝒜).toReal ≤ overBudget S + 11 * S.cap * N / 2 ^ 384 + N ^ 2 / 2 ^ 512 :=
    ENNReal.toReal_le_of_le_ofReal (by have := overBudget_nonneg (S := S); positivity) hB
  have h5 : (4 * S.cap / 2 ^ 512 : ℝ) ≤ S.cap * N / 2 ^ 384 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) ^ 512 = 2 ^ 384 * 2 ^ 128 := by rw [← pow_add]
    rw [this]
    have key : (4 : ℝ) ≤ N * 2 ^ 128 := by
      have : (1 : ℝ) ≤ 2 ^ 128 := one_le_pow₀ (by norm_num)
      nlinarith
    have hp : (0 : ℝ) ≤ S.cap * 2 ^ 384 := by positivity
    calc 4 * (S.cap : ℝ) * 2 ^ 384 = S.cap * 2 ^ 384 * 4 := by ring
      _ ≤ S.cap * 2 ^ 384 * (N * 2 ^ 128) := mul_le_mul_of_nonneg_left key hp
      _ = S.cap * N * (2 ^ 384 * 2 ^ 128) := by ring
  have hs : small S q = 16 * S.cap * N / 2 ^ 384 + N ^ 2 / 2 ^ 512 := by
    unfold small; rw [hN]
    have : (2 : ℝ) ^ 512 = 2 ^ 128 * 2 ^ 384 := by rw [← pow_add]
    rw [this]; field_simp
  calc Pr (gameE S noReuse 𝒜)
      ≤ ShortLived.chance S (embed o₀ 𝒜) + (badD o₀ 𝒜).toReal + (badB o₀ 𝒜).toReal + 4 * S.cap / 2 ^ 512 := h1
    _ ≤ shortBound S W eS μ q (embed o₀ 𝒜) + 3 * S.cap * N / 2 ^ 384 +
          (overBudget S + 11 * S.cap * N / 2 ^ 384 + N ^ 2 / 2 ^ 512) + S.cap * N / 2 ^ 384 := by gcongr
    _ ≤ shortBound S W eS μ q (embed o₀ 𝒜) + overBudget S + small S q := by
        rw [hs]; have : (0 : ℝ) ≤ S.cap * N / 2 ^ 384 := by positivity
        have e3 : 3 * (S.cap : ℝ) * N / 2 ^ 384 = 3 * (S.cap * N / 2 ^ 384) := by ring
        have e11 : 11 * (S.cap : ℝ) * N / 2 ^ 384 = 11 * (S.cap * N / 2 ^ 384) := by ring
        have e16 : 16 * (S.cap : ℝ) * N / 2 ^ 384 = 16 * (S.cap * N / 2 ^ 384) := by ring
        rw [e3, e11, e16]; linarith
end Freshet.Core.Games
