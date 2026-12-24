import LowerBounds.Aggregate.Proof.World
/-! # Top theorems on the size of aggregates -/
namespace LowerBounds.Aggregate

theorem must_call : MustCall := must_call_holds
theorem size : Size := size_of_rate
theorem size_capped : SizeCapped := size_of_cap
theorem size_returned : SizeReturned := size_of_returns
theorem hedging : Hedging := hedging_holds
theorem spread65 : MLDSA.Spread65 := MLDSA.spread65_holds
theorem passes65 : MLDSA.Passes65 := MLDSA.passes65_holds
theorem size65 : MLDSA.Size65 := MLDSA.size65_holds
end LowerBounds.Aggregate
