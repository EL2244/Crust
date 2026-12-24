import Ml87.Glaze.Joined.Proof.Engine.HonestMain
import Ml87.Glaze.Joined.Proof.Runs.Driven
-- A copy of `Glaze.Joined.Proof.Runs.OnEngine` at the constants of ML-DSA-87.
/-! # The protocol signs on the engine -/
namespace Glaze.Game.Joined

theorem engineSigns : OnEngine.Signs := OnEngine.signs_of OnEngine.plays

end Glaze.Game.Joined
