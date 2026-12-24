import LowerBounds.Aggregate.History.Proof.Hedged
/-! # Top theorems on messages that a history picks -/
namespace LowerBounds.Aggregate

theorem size_history : SizeAfter := size_after
theorem size65_history : MLDSA.Size65After := MLDSA.size65_after
end LowerBounds.Aggregate
