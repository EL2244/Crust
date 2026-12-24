import LowerBounds.Aggregate.Quantum.Proof.Seeded
/-! # Top theorems on the size of aggregates, for calls in superposition -/
namespace LowerBounds.Aggregate.Quantum

theorem size : Size := size_holds
theorem hedging : Hedging := hedging_holds
theorem size65 : Size65 := size65_holds
theorem seeding : Seeding := seeding_holds
theorem size65_seeded_capped : Size65SeededCapped := size65_seeded_capped_holds
theorem size65_seeded : Size65Seeded := size65_seeded_holds
end LowerBounds.Aggregate.Quantum
