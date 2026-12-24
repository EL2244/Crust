import Graupel.Adaptive.Quantum.Proof.AfterMore.Seeds
import Graupel.Adaptive.Quantum.Proof.AfterMore.Solvers
/-! # The top theorems by hashes after an altered dealer and on seeds, against calls in superposition -/
namespace Graupel.Adaptive.After.More
theorem games_tied : Tied := tied
theorem by_hashes : ByHashes := byHashes
theorem solvers_lifted : Lifted := lifted
theorem on_seeds : Seeded := seeded
theorem seeded_lifted : SeededLifted := seededLifted
end Graupel.Adaptive.After.More
namespace Graupel.Adaptive.Seeds
theorem from_standard : FromStandard := fromStandard
theorem solvers_solved : Solved := solved
end Graupel.Adaptive.Seeds
