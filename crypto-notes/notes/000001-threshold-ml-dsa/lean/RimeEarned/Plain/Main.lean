import RimeEarned.Plain.Proof
/-! # The top theorems on wins with no condition on counts -/
namespace RimeEarned.Plain.Main
/-- For a sparing adversary the condition on counts in the wins is idle. -/
theorem idle : RimeEarned.Plain ∧ AnySet.Plain := ⟨RimeEarned.plain, AnySet.plain⟩
/-- Theorem 1 with no condition on counts in the win. -/
theorem unforgeable : PlainUnforgeable ∧ AnySet.PlainUnforgeable := ⟨plainUnforgeable, AnySet.plainUnforgeable⟩
end RimeEarned.Plain.Main
