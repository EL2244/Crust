import Graupel.Proof.Strong.Release.SeededSolvers
/-! # The top theorems on the strong and one-more forms of Graupel at a true release

The statements are in Graupel/Statement/Strong/Release, and the controls in Graupel/Witness/Strong/Release. -/
namespace Graupel
open Release.Marks
theorem strongly_unforgeable_at_release : StronglyUnforgeableAtRelease := (strong_of hops).1
theorem quantum_strongly_unforgeable_at_release : QuantumStronglyUnforgeableAtRelease := (strong_of hops).2
theorem one_more_unforgeable_at_release : OneMoreUnforgeableAtRelease := (more_of hops).1
theorem quantum_one_more_unforgeable_at_release : QuantumOneMoreUnforgeableAtRelease := (more_of hops).2
theorem list_unforgeable_at_release : ListUnforgeableAtRelease := (list_of hops).1
theorem quantum_list_unforgeable_at_release : QuantumListUnforgeableAtRelease := (list_of hops).2
theorem unforgeable_by_points : UnforgeableByPoints := (points_of hops).1
theorem quantum_unforgeable_by_points : QuantumUnforgeableByPoints := (points_of hops).2
theorem strong_release_in_clear : Release.Marks.InClear := Release.Marks.inClear
theorem strongly_unforgeable_in_clear : Release.Marks.ClearBounds := Release.Marks.clearBounds
theorem strong_costs_at_release : Release.Marks.Costs := Release.Marks.costs
theorem strong_solvers_named_at_release : Release.Marks.Solver.Named := Release.Marks.Solver.named
theorem strong_solvers_lifted_at_release : Release.Marks.Solver.Lifted := Release.Marks.Solver.lifted
theorem strong_solvers_few_at_release : Release.Marks.Solver.Few := Release.Marks.Solver.fewer
theorem strong_release_from_standard : Release.Marks.FromStandard := Release.Marks.fromStandard
theorem strong_seeded_at_release : Release.Marks.Seeded := Release.Marks.seeded
theorem seeded_by_points : Release.Marks.SeededByPoints := Release.Marks.seededByPoints
theorem quantum_seeded_by_points : Release.Marks.QuantumSeededByPoints := Release.Marks.quantumSeededByPoints
theorem strong_forms_seeded : Release.Marks.SeededForms := Release.Marks.seededForms
theorem quantum_strong_forms_seeded : Release.Marks.QuantumSeededForms := Release.Marks.quantumSeededForms
theorem strong_solvers_lifted_seeded : Release.Marks.SeededLifted := Release.Marks.seededLifted
end Graupel
