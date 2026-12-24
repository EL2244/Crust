import Graupel.Flat.Proof.Counts
import Graupel.Flat.Proof.Named
import Graupel.Flat.Proof.Seeded
import Graupel.Flat.Proof.Top
import Graupel.Flat.Proof.Written.All
/-! # The top theorems on flat Graupel -/
namespace Graupel.Flat
theorem unforgeable : Unforgeable := joined hops
theorem public_counts : PublicCounts := publicCounts
theorem solver_costs : Costs := costs
theorem solvers_named : Solver.Named := Solver.solvers_named
theorem generator_from_lwe : Blocks.Claim := Blocks.from_lwe
theorem from_lwe : FromLwe := fromLwe unforgeable costs
theorem from_lattices : FromLattices := fromLattices unforgeable
theorem from_lwe_and_lattices : FromLweAndLattices := fromLweAndLattices unforgeable costs
theorem as_written : AsWritten := asWritten hops
theorem seeded : Seeded := seeded_of unforgeable
end Graupel.Flat
