import MoulinUnaided.Proof.Shared.LowAll
import MoulinUnaided.Proof.Whole.Committees.StayTops
import MoulinUnaided.Proof.Whole.Flat.Top
open MoulinUnaided.Whole.Committees.OneWorld
namespace MoulinUnaided.Whole.Lines
open MoulinUnaided.Box MoulinUnaided.Join Moulin.Engine
theorem claims_from (h : Splits) : Claims :=
  claims_of Common.Hop.tools ⟨Parts.low, Committees.OneWorld.above, fronts, h, passing⟩ Moulin.Proof.Chain.bound_holds CheckKeys.relaxes fun _ => CheckLayer.outs.2
end MoulinUnaided.Whole.Lines
