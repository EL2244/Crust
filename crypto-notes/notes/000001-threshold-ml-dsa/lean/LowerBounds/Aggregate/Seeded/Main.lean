import LowerBounds.Aggregate.Seeded.Proof.Size
/-! # Top theorems on keys from seeds -/
namespace LowerBounds.Aggregate

theorem seeding : Seeding := seeding_holds
theorem size65_seeded : MLDSA.Size65Seeded := MLDSA.size65_seeded_holds
theorem size65_seeded_uncapped : MLDSA.Size65SeededUncapped := MLDSA.size65_seeded_uncapped_holds
end LowerBounds.Aggregate
