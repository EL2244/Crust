import LowerBounds.Aggregate.Uncapped.Proof
/-! # Top theorems on signers that go on past a cap -/
namespace LowerBounds.Aggregate

theorem size65_uncapped : MLDSA.Size65Uncapped := MLDSA.size65_uncapped_holds
theorem capTerm : MLDSA.CapTerm := MLDSA.capTerm_holds
end LowerBounds.Aggregate
