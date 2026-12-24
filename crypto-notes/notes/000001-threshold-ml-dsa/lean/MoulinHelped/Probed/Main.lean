import MoulinHelped.Probed.Proof.Claims
import MoulinHelped.Probed.Proof.Algorithm
import MoulinHelped.Probed.Proof.Light
/-! # The theorems on the game with tests of a verdict -/
namespace MoulinHelped.Probed
theorem unforgeable : Unforgeable := classical
theorem unforgeable_from_lattices : UnforgeableFromLattices := fromLattices
theorem unforgeable_from_stock : UnforgeableFromStock := fromStock
theorem unforgeable_quantum : UnforgeableQuantum := quantum
theorem forger_is_algorithm : ForgerIsAlgorithm := KeyOnly.algorithmProbed
theorem solvers_are_algorithms : SolversAreAlgorithms := KeyOnly.solversProbed
theorem light_solvers : Light := light
theorem light_solvers_are_algorithms : LightAlgorithms := lightAlgorithms
theorem secret_from_key_only : SecretFromKeyOnly := secret
theorem against_classical : AgainstClassical := againstClassical
theorem against_quantum : AgainstQuantum := againstQuantum
theorem same_beside : SameBeside := fun _ _ z h => hostProbed_other _ _ h z
theorem same_chance : SameChance := sameChance
theorem test_is_verdict : TestIsVerdict := testIsVerdict
end MoulinHelped.Probed
