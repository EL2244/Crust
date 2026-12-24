import MoulinMajority.Adaptive.OnBytes.Proof.ByteReduced
import MoulinMajority.Adaptive.OnBytes.Proof.KemSeeded
import MoulinMajority.Adaptive.OnBytes.Proof.LinkCountAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkDeferAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkGuessAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkHideAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkHpairAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkKept
import MoulinMajority.Adaptive.OnBytes.Proof.LinkMachClash
import MoulinMajority.Adaptive.OnBytes.Proof.LinkMachHit
import MoulinMajority.Adaptive.OnBytes.Proof.LinkMachJoin
import MoulinMajority.Adaptive.OnBytes.Proof.LinkNameAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPairAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlaceAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkStepAll
import MoulinMajority.Adaptive.OnBytes.Proof.RingAll
import MoulinMajority.Adaptive.OnBytes.Proof.SharpFairAll
import MoulinMajority.Adaptive.OnBytes.Proof.SharpJoin
/-! # All steps -/
namespace MoulinMajority.Adaptive.OnBytes.Linking
theorem steps : Steps :=
  ⟨seeded, named, paired, hidePair, guessed, hideName, deferred, joined, placing, stepped, kept, clash, hit, counts⟩
theorem linked : ChannelsIdeal := channels_of steps ringed safeFair wireFair callsAbove
end MoulinMajority.Adaptive.OnBytes.Linking
