import Graupel.Proof.IdealKeygen.Resharing.Capsules
import Graupel.Proof.IdealKeygen.Resharing.Chain
import Graupel.Proof.IdealKeygen.Resharing.Join
import Graupel.Proof.IdealKeygen.Resharing.Middle
import Graupel.Proof.IdealKeygen.Resharing.Mirror
import Graupel.Proof.IdealKeygen.Resharing.MirrorRun
import Graupel.Proof.IdealKeygen.Resharing.Mus
import Graupel.Proof.IdealKeygen.Resharing.Offsets
import Graupel.Proof.IdealKeygen.Resharing.Real
import Graupel.Proof.IdealKeygen.Resharing.Transport
import Graupel.Proof.IdealKeygen.Resharing.Twins
import Graupel.Proof.IdealKeygen.Resharing.Upper
/-! # Graupel across resharing after the ideal key generation: all hops -/
namespace Graupel.Reshare.AfterKeygen
theorem hops : Hops := ⟨layered_of moved_eq steps_silent chain, tests, flat, coins, new, placed, mus, sorted_ge, mirrors_of simulated,
  waited, agrees, freshly, relayed, ranged, hop5, known⟩
theorem unforgeable : Unforgeable := unforgeable_of hops
theorem quantumUnforgeable : QuantumUnforgeable := quantumUnforgeable_of hops
theorem idealLinks : Ideal ∧ Shown ∧ IdealAnswered ∧ Linked :=
  ⟨ideal_of hops, fun _ => ideal_of hops _, idealAnswered, fun _ _ _ F C A => linked_le F C A hops⟩
theorem fromStandard : Solver.FromStandard := Solver.fromStandard_of unforgeable quantumUnforgeable
end Graupel.Reshare.AfterKeygen
