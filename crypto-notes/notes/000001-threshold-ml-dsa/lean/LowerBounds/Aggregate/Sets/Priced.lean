import LowerBounds.Aggregate.Sets.Main
/-! # The first term of the error, priced by a level of security

Let a forger of work `W` win with chance at most `W / 2^181`, where each call and each session counts 1. The redirecting forger
and the run around it then have work at most `q₀ + Q + n + 1`, so the term `q ε` grows with the product of two counts. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets.Priced

/-- **At a level of 181 bits**, `2^64` challenge calls of the corrupt side, `2^88` calls before the session, `2^88` in it and
`2^88` sessions leave an error of at most `2^-27` in all. -/
theorem small (q₀ Q q n : ℕ) (ε : ℝ) (h₀ : q₀ ≤ 2 ^ 88) (hQ : Q ≤ 2 ^ 88) (hq : q ≤ 2 ^ 64) (hn : n ≤ 2 ^ 88)
    (hε : ε ≤ (q₀ + Q + n + 1) / 2 ^ 181) : error q₀ Q q n (2 ^ 256) (2 ^ 256) (2 ^ 512) ε ≤ 1 / 2 ^ 27 := by
  have a : (q₀ : ℝ) ≤ 2 ^ 88 := by exact_mod_cast h₀
  have b : (Q : ℝ) ≤ 2 ^ 88 := by exact_mod_cast hQ
  have c : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have d : (n : ℝ) ≤ 2 ^ 88 := by exact_mod_cast hn
  refine (numbers q₀ Q q n ε (h₀.trans (by norm_num)) (hQ.trans (by norm_num)) (hn.trans (by norm_num))).trans ?_
  calc _ ≤ (q : ℝ) * ((q₀ + Q + n + 1) / 2 ^ 181) + 1 / 2 ^ 152 := by gcongr
    _ ≤ 2 ^ 64 * ((2 ^ 88 + 2 ^ 88 + 2 ^ 88 + 1) / 2 ^ 181) + 1 / 2 ^ 152 := by gcongr
    _ ≤ _ := by norm_num

/-- **Control.** At this price the error reaches 1 once the product of the two counts reaches `2^181`. -/
theorem void (q₀ Q q n g f d : ℕ) (h : 2 ^ 181 ≤ q * (q₀ + Q + n + 1)) :
    1 ≤ error q₀ Q q n g f d ((q₀ + Q + n + 1) / 2 ^ 181) := by
  have a : (2 : ℝ) ^ 181 ≤ q * (q₀ + Q + n + 1) := by exact_mod_cast h
  have c : (1 : ℝ) ≤ q * ((q₀ + Q + n + 1) / 2 ^ 181) := by
    rw [← mul_div_assoc]; exact (one_le_div (by positivity)).2 a
  have e : (0 : ℝ) ≤ q₀ / g + (q₀ + Q + n) / f + 2 * Q * (q₀ + Q) / d := by positivity
  unfold error
  linarith
end LowerBounds.Aggregate.Sets.Priced
