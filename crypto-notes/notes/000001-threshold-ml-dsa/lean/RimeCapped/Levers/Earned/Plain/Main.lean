import RimeCapped.Levers.Earned.Plain.Proof
/-! # The top theorems on wins with no condition on counts, with levers -/
namespace RimeCapped.Levers.Earned.Plain.Main
/-- For a sparing adversary the condition on counts in the wins is idle. -/
theorem idle : Earned.Plain ∧ AnySet.Plain := ⟨Earned.plain, AnySet.plain⟩
/-- Theorem 1 in numbers at rows 1, 2 and 5, with no condition on counts in the win. -/
theorem figures : PlainFigures ∧ AnySet.PlainFigures := ⟨plainFigures, AnySet.plainFigures⟩
/-- The bound in numbers at rows 1 and 2, at any pass rate of the key check. -/
theorem anyRate : AnyRate := Earned.anyRate
end RimeCapped.Levers.Earned.Plain.Main
