import MoulinHelped.Proof.KemAll
import MoulinHelped.Proof.KemSeeded
import MoulinHelped.Proof.LinkCountAll
import MoulinHelped.Proof.LinkDeferAll
import MoulinHelped.Proof.LinkGuessAll
import MoulinHelped.Proof.LinkHideAll
import MoulinHelped.Proof.LinkHpairAll
import MoulinHelped.Proof.LinkKept
import MoulinHelped.Proof.LinkMachClash
import MoulinHelped.Proof.LinkMachJoin
import MoulinHelped.Proof.LinkNameAll
import MoulinHelped.Proof.LinkPairAll
import MoulinHelped.Proof.LinkPlaceAll
import MoulinHelped.Proof.LinkStepAll
import MoulinHelped.Proof.SharpJoin
namespace MoulinHelped
open MoulinHelped.Linking
theorem linked : ChannelsIdeal :=
  linked_sharp_of seeded ringed named Linking.paired hidePair guessed hideName deferred joined placing stepped Linking.kept clash hit
    Linking.counts
end MoulinHelped
