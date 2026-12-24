import Moulin.IdealSigner.Proof.Cheap
import Moulin.IdealSigner.Proof.Shake
import Moulin.IdealSigner.Witness.Shake
import Moulin.IdealSigner.Statement.Claim
/-! # The theorems on the ideal signer -/
namespace Moulin.IdealSigner
theorem secure_classical : Classical := classical
theorem secure_quantum : Quantum := quantum
theorem base_positive : Positive := positive
theorem in_numbers : Figure := figure
theorem solvers_cheap : Cheap := cheap
theorem sampler_charged : Masks := masks
theorem to_stock : ToStock := toStock_holds
theorem at_stock : AtStock := atStock
theorem shake_classical : Shake.Classical := Shake.classical
theorem shake_quantum : Shake.Quantum := Shake.quantum
theorem shake_cheap : Shake.Cheap := Shake.cheap
theorem claim : Claim :=
  ⟨classical, quantum, positive, figure, cheap, masks, toStock_holds, atStock, Shake.classical, Shake.quantum, Shake.cheap⟩
theorem signs : Witness.Signs := Witness.signs
theorem forges : Witness.Forges := Witness.forges
theorem probes : Witness.Probes := Witness.probes
theorem refused : Witness.Refused := Witness.refused
theorem shake_plays : Shake.Witness.Plays := Shake.Witness.plays
theorem shake_probes : Shake.Witness.Probes := Shake.Witness.probes
end Moulin.IdealSigner
