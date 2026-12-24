import MoulinMajority.Proof.KemAll
import MoulinMajority.Proof.KemSeeded
import MoulinMajority.Proof.LinkCountAll
import MoulinMajority.Proof.LinkDeferAll
import MoulinMajority.Proof.LinkGuessAll
import MoulinMajority.Proof.LinkHideAll
import MoulinMajority.Proof.LinkHpairAll
import MoulinMajority.Proof.LinkKept
import MoulinMajority.Proof.LinkMachClash
import MoulinMajority.Proof.LinkMachJoin
import MoulinMajority.Proof.LinkNameAll
import MoulinMajority.Proof.LinkPairAll
import MoulinMajority.Proof.LinkPlaceAll
import MoulinMajority.Proof.LinkStepAll
import MoulinMajority.Proof.SharpJoin
namespace MoulinMajority
open MoulinMajority.Linking
theorem linked : ChannelsIdeal :=
  linked_sharp_of seeded ringed named Linking.paired hidePair guessed hideName deferred joined placing stepped Linking.kept clash hit
    Linking.counts
end MoulinMajority
