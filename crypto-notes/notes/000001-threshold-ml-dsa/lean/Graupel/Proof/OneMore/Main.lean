import Graupel.Proof.OneMore.Join
import Graupel.Proof.OneMore.LowDrop
open Graupel.OneMore Graupel.Proof
/-! # Graupel: the theorems on one-more unforgeability -/
namespace Graupel
theorem OneMore.both : OneMoreUnforgeable ∧ QuantumOneMoreUnforgeable := strong_of sifted
  (dropped unpacks) fun C v _ room =>
    ⟨fun E B => Sign.Low.sift_bounds C E B v room, fun B => Sign.Low.drop_bounds C B v room⟩
theorem Top.oneMoreUnforgeable : OneMoreUnforgeable := OneMore.both.1
theorem Top.quantumOneMoreUnforgeable : QuantumOneMoreUnforgeable := OneMore.both.2
end Graupel
