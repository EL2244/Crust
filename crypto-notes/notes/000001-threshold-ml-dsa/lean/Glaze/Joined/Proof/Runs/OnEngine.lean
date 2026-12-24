import Glaze.Joined.Proof.Engine.HonestMain
import Glaze.Joined.Proof.Runs.Driven
/-! # The protocol signs on the engine -/
namespace Glaze.Game.Joined

theorem engineSigns : OnEngine.Signs := OnEngine.signs_of OnEngine.plays

end Glaze.Game.Joined
