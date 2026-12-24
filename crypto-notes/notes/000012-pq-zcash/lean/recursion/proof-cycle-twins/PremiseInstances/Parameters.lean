import PremiseInstances.CountClause
/-! The bounds of the four ends at the page's parameters: digests of 256 bits, round errors 2^-132, 191/2^192 and 2^-140,
237 opened columns, 16 states in a fold step, two history formats. -/
namespace LazyTwins.Sys.Whole
/-- the bound of `full_twins`, less the term for keys -/
noncomputable def kapFull (Q : ℕ) : ℝ := kapRows (J := Unit) (1 / 2 ^ 256) (fun _ => 1 / 2 ^ 132) (fun _ => 237) (191 / 2 ^ 192) 16 Q +
  Q * (1 / 2 ^ 256) + (2 : ℕ) * (Q * (1 / 2 ^ 140) + Q ^ 2 * (1 / 2 ^ 256) / 2)
/-- the bound of `light_twins` and `light_game`, less the terms for keys and for a preimage of the constant -/
noncomputable def kapLight (Q : ℕ) : ℝ := kapLt (J := Unit) (1 / 2 ^ 256) (fun _ => 1 / 2 ^ 132) (fun _ => 237) (191 / 2 ^ 192) 16 2 (1 / 2 ^ 140) Q
theorem kapFull_le (Q : ℕ) : kapFull Q ≤ 1.01 * Q / 2 ^ 132 + 67 * Q ^ 2 / 2 ^ 256 := by
  have q : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have q2 : (0 : ℝ) ≤ Q ^ 2 := by positivity
  simp only [kapFull, kapRows, Finset.univ_unique, Finset.sum_singleton]
  push_cast
  linarith
theorem kapLight_le (Q : ℕ) : kapLight Q ≤ 1.01 * Q / 2 ^ 132 + 67 * Q ^ 2 / 2 ^ 256 := by
  have q : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have q2 : (0 : ℝ) ≤ Q ^ 2 := by positivity
  simp only [kapLight, kapLt, Finset.univ_unique, Finset.sum_singleton]
  push_cast
  linarith
/-- at 2^124 queries the whole bound is below one half -/
theorem below_half : (1.01 * (2 ^ 124 : ℕ) / 2 ^ 132 + 67 * (2 ^ 124 : ℕ) ^ 2 / 2 ^ 256 + 1 / 2 ^ 222 : ℝ) < 1 / 2 := by norm_num
end LazyTwins.Sys.Whole
#print axioms LazyTwins.Sys.Whole.kapFull_le
#print axioms LazyTwins.Sys.Whole.kapLight_le
#print axioms LazyTwins.Sys.Whole.below_half
