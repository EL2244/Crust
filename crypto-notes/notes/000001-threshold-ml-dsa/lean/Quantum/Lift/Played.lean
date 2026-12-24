import Quantum.Lift.Proof.Played
/-! # The shared games under quantum queries: the theorems -/
namespace Quantum.Lift
theorem played : ThresholdPlayed ∧ ForgeryPlayed ∧ ClassicalPlays ∧ LoggedFails :=
  ⟨Lifting.thresholdPlayed, Lifting.forgeryPlayed, Lifting.classicalPlays, Lifting.loggedFails⟩
theorem stockAtDepth : StockAtDepth := Lifting.stockAtDepth
end Quantum.Lift
