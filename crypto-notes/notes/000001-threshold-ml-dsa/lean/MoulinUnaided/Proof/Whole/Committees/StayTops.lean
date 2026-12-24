import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Whole.Committees.DigCoded
import MoulinUnaided.Proof.Whole.Committees.KeyRows
import MoulinUnaided.Proof.Whole.Committees.KeyTop
import MoulinUnaided.Proof.Whole.Committees.StayAboveTop
import MoulinUnaided.Proof.Whole.Committees.StayCount
import MoulinUnaided.Proof.Whole.Committees.StayNet
import MoulinUnaided.Proof.Whole.Committees.StayPart
open MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise.OnHosts
namespace MoulinUnaided.Whole.Committees.OneWorld
open MoulinUnaided.Box MoulinUnaided.Join Moulin.Engine
theorem parts : Parts := ⟨Pairwise.OnHosts.linked, Pairwise.OnHosts.passing, OnHosts.priced, Lines.Stay.netted, Lines.Stay.parts,
  Lines.Stay.passing⟩
theorem above : Above := above_of parts
theorem fronts : Fronts := fronts_of Common.Hop.tools parts
end MoulinUnaided.Whole.Committees.OneWorld
