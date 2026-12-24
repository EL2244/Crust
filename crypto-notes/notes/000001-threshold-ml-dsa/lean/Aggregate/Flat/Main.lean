import Aggregate.Flat.Proof.Bounds
import Aggregate.Flat.Proof.Digest.Meaning
import Aggregate.Flat.Proof.Digest.Ring
import Aggregate.Flat.Proof.Digest.Round
import Aggregate.Flat.Proof.DigestBounds
import Aggregate.Flat.Proof.DigestComplete
import Aggregate.Flat.Proof.Fill.Join
import Aggregate.Flat.Proof.Hashed.Vr
import Aggregate.Flat.Proof.Slot
/-! The theorems on flat Moraine, without and with a digest. The claims stand in `Aggregate.Flat.Statement` and the files below it. -/
namespace Aggregate.Flat
theorem shaped : Shaped :=
  Proof.shaped
theorem frontSound : FrontSound :=
  Proof.frontSound
theorem meaning : Meaning :=
  Proof.meaning
theorem decoded : Decoded :=
  Proof.decoded
theorem extracts : Extracts :=
  Proof.extracts
theorem bound : ClassicalBound :=
  Proof.bound
theorem quantumBound : QuantumBound :=
  Proof.quantumBound
theorem digestRingSound : DigestRingSound :=
  DigestRing.digestRingSound
theorem digestMeaning : DigestMeaning :=
  DigestRing.digestMeaning
theorem digestFrontSound : DigestFrontSound :=
  Proof.digestFrontSound
theorem digestExtracts : DigestExtracts :=
  Proof.digestExtracts
theorem digestBound : DigestBound :=
  Proof.digestBound
theorem rounding : Rounding :=
  Proof.rounding
theorem fills : Fills :=
  Proof.fills
theorem complete : Complete :=
  Proof.complete
theorem digestComplete : DigestComplete :=
  Proof.digestComplete
theorem accepted : Accepted :=
  Proof.accepted
theorem digestAccepted : DigestAccepted :=
  Proof.digestAccepted
end Aggregate.Flat
