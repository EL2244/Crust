import Aggregate.Half.Proof.Signed
import Aggregate.Half.Proof.Joined
import Aggregate.Half.Proof.LatticesQuantum
import Aggregate.Half.Proof.Lattices
import Aggregate.Flat.Proof.Hashed.PlayAll
import Aggregate.Half.Proof.Bounds
import Aggregate.Half.Proof.Complete
import Aggregate.Half.Proof.LatticesNear
import Aggregate.Half.Proof.Relax
import Aggregate.Half.Proof.Sound
/-! The theorems on the half aggregate at category 3. The claims stand in `Aggregate.Half.Statement` and the files below it, and `Complete` in `Aggregate.Registered.Statement.Complete`. -/
namespace Aggregate.Half
theorem sound : Sound :=
  Proof.sound
theorem decoded : Decoded :=
  Proof.decoded
theorem extracts [Shake] : Extracts :=
  Proof.extracts
theorem classical [Shake] : Bounds :=
  Proof.classical
theorem quantum [Shake] : QuantumBounds :=
  Proof.quantum
theorem onDemand [Shake] : OnDemand :=
  Proof.onDemand
theorem relaxes : Relaxes :=
  Proof.relaxes
theorem complete : Complete :=
  Proof.complete
theorem solves : Solves :=
  Proof.solves
theorem onHash : OnHash :=
  Proof.onHash
theorem fromLattices (G b B) : FromLattices G b B :=
  Proof.fromLattices G b B
theorem fromLatticesQuantum (G b) : FromLatticesQuantum G b :=
  Proof.fromLatticesQuantum G b
theorem runs (G b) : Runs G b :=
  Proof.runs G b
theorem lossSize (G b) : LossSize G b :=
  Proof.lossSize G b
theorem joined : Joined :=
  Proof.joined
theorem averaged : Averaged :=
  Proof.averaged
theorem averagedByDigest : AveragedByDigest :=
  Proof.averagedByDigest
end Aggregate.Half
