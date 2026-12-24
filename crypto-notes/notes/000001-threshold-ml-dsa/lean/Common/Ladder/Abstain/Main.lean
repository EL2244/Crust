import Common.Ladder.Proof.Abstain
/-! # A hybrid against solvers that may abstain -/
namespace Common.Ladder.Abstain.Main
/-- In the measure of Micciancio and Walter, a hybrid of L steps at advantage a raises the root of the chance of a win by at most L times the root of 2a. -/
theorem hybrid : AbstainHybrid := Ladder.abstainHybrid
/-- Chances that grow as the square of the step keep each step within a, so the factor L squared is needed. -/
theorem tight : AbstainTight := Ladder.abstainTight
end Common.Ladder.Abstain.Main
