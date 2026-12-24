import Ml87.Glaze.Moulin.Proof.Engine.EndCountBuilt
import Ml87.Glaze.Moulin.Proof.Engine.EndCountMember
import Ml87.Glaze.Moulin.Proof.Engine.EndDraws
-- A copy of `Moulin.Proof.Engine.End`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.End

theorem draws : Draws := draws_of counts built
end Moulin.Engine.End
