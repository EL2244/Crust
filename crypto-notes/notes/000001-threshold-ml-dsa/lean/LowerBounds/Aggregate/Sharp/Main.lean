import LowerBounds.Aggregate.Sharp.Proof.Size
import LowerBounds.Aggregate.Sharp.Proof.Whole
/-! # Top theorems on the sharper constant -/
namespace LowerBounds.Aggregate

theorem passes65_sharp : MLDSA.Passes65Sharp := MLDSA.passes65_sharp_holds
theorem size65_sharp : MLDSA.Size65Sharp := MLDSA.size65_sharp_holds
theorem size65_seeded_sharp : MLDSA.Size65SeededSharp := MLDSA.size65_seeded_sharp_holds
theorem size65_uncapped_sharp : MLDSA.Size65UncappedSharp := MLDSA.size65_uncapped_sharp_holds
theorem size65_seeded_uncapped_sharp : MLDSA.Size65SeededUncappedSharp := MLDSA.size65_seeded_uncapped_sharp_holds
theorem capTerm_sharp : MLDSA.CapTermSharp := MLDSA.capTerm_sharp_holds
theorem whole65_sharp : MLDSA.Whole65Sharp := MLDSA.whole65_sharp_holds
end LowerBounds.Aggregate
