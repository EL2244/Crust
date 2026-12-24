import MoulinHelped.Adaptive.OnBytes.Proof.ByteReduced
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeeded
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkDeferAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkGuessAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHpairAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKept
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachClash
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachHit
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachJoin
import MoulinHelped.Adaptive.OnBytes.Proof.LinkNameAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPairAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepAll
import MoulinHelped.Adaptive.OnBytes.Proof.RingAll
import MoulinHelped.Adaptive.OnBytes.Proof.SharpFairAll
import MoulinHelped.Adaptive.OnBytes.Proof.SharpJoin
/-! # All steps -/
namespace MoulinHelped.Adaptive.OnBytes.Linking
theorem steps : Steps :=
  ⟨seeded, named, paired, hidePair, guessed, hideName, deferred, joined, placing, stepped, kept, clash, hit, counts⟩
theorem linked : ChannelsIdeal := channels_of steps ringed safeFair wireFair callsAbove
end MoulinHelped.Adaptive.OnBytes.Linking
