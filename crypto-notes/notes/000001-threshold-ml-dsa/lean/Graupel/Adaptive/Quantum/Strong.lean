import Graupel.Adaptive.Quantum.Proof.Strong.All
import Graupel.Adaptive.Quantum.Proof.StrongAfter.All
/-! # The top theorems on the strong forms of Graupel under adaptive corruption, against calls in superposition -/
namespace Graupel.Adaptive.Strong
theorem by_points : ByPoints := byPoints_of hops
theorem by_hashes : ByHashes := byHashes_of hops
theorem solvers_named : Named := named
theorem solvers_lifted : Lifted := lifted
theorem from_standard : FromStandard := fromStandard_of by_points by_hashes
theorem games_tied : Tied := tied
theorem in_clear : InClear := inClear_of hops
theorem clear_from_standard : ClearFromStandard := clearFromStandard_of in_clear
theorem seeded : Seeded := seeded_of hops
theorem seeded_lifted : SeededLifted := seededLifted
end Graupel.Adaptive.Strong
namespace Graupel.Adaptive.After.Strong
theorem altered : Altered := altered_of hops
theorem solvers_lifted : Lifted := lifted
theorem from_standard : FromStandard := fromStandard_of altered
end Graupel.Adaptive.After.Strong
