/-- The two shifts by which the manual describes vpmulhrsw equal the single rounding shift of the model. -/
theorem PQ.Models.rounding (p : Int) : (p / 2 ^ 14 + 1) / 2 = (p + 2 ^ 14) / 2 ^ 15 := by omega
