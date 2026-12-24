import Aggregate.Flat.Proof.DigestComplete
import Aggregate.Flat.Proof.Hashed.PlayAll
import Aggregate.Flat3.Proof.Bounds
import Aggregate.Flat3.Proof.Front
/-! The theorems on flat Moraine at category 3. The claims stand in `Aggregate.Flat3.Statement` and the files below it, and `Complete` in `Aggregate.Flat.Statement.DigestComplete`. -/
namespace Aggregate.Flat3
theorem frontShaped : FrontShaped :=
  Proof.frontShaped
theorem frontSound : FrontSound :=
  Proof.frontSound
theorem decoded : Decoded :=
  Proof.decoded
theorem extracts : Extracts :=
  Proof.extracts
theorem classical : Bounds :=
  Proof.classical
theorem quantum : QuantumBounds :=
  Proof.quantum
theorem complete : Complete :=
  Proof.complete
theorem onHash : OnHash :=
  Proof.onHash
end Aggregate.Flat3
