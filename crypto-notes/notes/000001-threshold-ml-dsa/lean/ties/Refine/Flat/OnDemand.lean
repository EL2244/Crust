import Refine.Flat.Main
import Refine.Flat.Proof.Game.Pure

/-! # The top theorems on draws on demand and on the outer interface -/

namespace Refine.Flat

theorem parsed : Parses := parses

theorem drawnOnDemand : Drawn := drawn

theorem boundOnDemand : BoundOnDemand := boundOnDemand_of holds ownListed Code.verifies

theorem pureBound : PureBound := pureBound_of holds ownListed Code.verifies

end Refine.Flat
