import Aggregate.Flat.Proof.Digest.Meaning
import Aggregate.Flat.Proof.DigestFrame
open Aggregate.Flat.DigestRing

/-! # Flat Moraine with a digest: the theorems -/

namespace Aggregate.Flat

theorem ringOwes : RingOwes := fun S hS => ⟨follows_ringTwo six four S 8 8 _, fun z h => ring142 S z hS h⟩
theorem Proof.digestFrontSound : DigestFrontSound := digestFront_sound ringOwes
theorem Proof.digestExtracts : DigestExtracts := digest_extracts ringOwes digestMeaning
theorem Proof.digestBound : DigestBound := digest_bound digestExtracts

end Aggregate.Flat
