import Moulin.IdealSigner.Proof.Released.Steps
import Moulin.IdealSigner.Proof.Released.Wrap
import Moulin.IdealSigner.Proof.Released.Ends
import Moulin.IdealSigner.Proof.Released.Digests
import Moulin.IdealSigner.Proof.Released.Cheap
import Moulin.IdealSigner.Released.Witness.Shake
/-! # The theorems on the ideal signer with late approval -/
namespace Moulin.IdealSigner.Released
theorem accept_rate : Rate := rate
theorem secure_classical : Classical := classical_of wraps ends digests
theorem secure_quantum : Quantum := quantum_of wraps ends digests
theorem to_stock : ToStock := toStock_holds
theorem at_stock : AtStock := atStock_of wraps ends toStock_holds
theorem base_positive : Positive := positive_of ends
theorem in_numbers : Figure := figure_of wraps ends digests
theorem solvers_cheap : Cheap := cheap
theorem covers_first : Stronger := stronger
theorem claim : Claim :=
  ⟨accept_rate, secure_classical, secure_quantum, to_stock, at_stock, base_positive, in_numbers, solvers_cheap, covers_first⟩
theorem sampler_charged : Masks := masks
theorem shake_classical : Shake.Classical := Shake.classical_of wraps ends digests
theorem shake_quantum : Shake.Quantum := Shake.quantum_of wraps ends digests
theorem shake_cheap : Shake.Cheap := Shake.cheap
theorem further : Further := ⟨sampler_charged, shake_classical, shake_quantum, shake_cheap⟩
theorem forges : Witness.Forges := Witness.forges
theorem leaves : Witness.Leaves := Witness.leaves
theorem meets : Witness.Meets := Witness.meets
theorem rejected : Witness.Rejected := Witness.rejected
theorem closed : Witness.Closed := Witness.closed
theorem own : Witness.Own := Witness.own
theorem plays : Witness.Plays := Witness.plays
theorem tight : Witness.Tight := Witness.tight
theorem shake_plays : Shake.Witness.Plays := Shake.Witness.plays
end Moulin.IdealSigner.Released
