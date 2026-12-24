import Ml87.Glaze.Groups.Proof.Engine.HonestMain
import Ml87.Glaze.Groups.Proof.Runs.Driven
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.OnEngine` for keys on small groups.
/-! # The protocol signs on the engine -/
namespace Glaze.Game.Joined

theorem engineSigns : OnEngine.Signs := OnEngine.signs_of OnEngine.plays

end Glaze.Game.Joined
