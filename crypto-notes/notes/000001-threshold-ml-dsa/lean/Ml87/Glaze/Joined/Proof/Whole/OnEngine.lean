import Ml87.Glaze.Joined.Proof.Draws.Whole
import Ml87.Glaze.Joined.Proof.Engine.Layout
import Ml87.Glaze.Joined.Proof.Engine.Main
import Ml87.Glaze.Joined.Proof.Whole.Main
-- A copy of `Glaze.Joined.Proof.Whole.OnEngine` at the constants of ML-DSA-87.
/-! # Theorem A and Corollary A1 on the engine: the theorems -/
namespace Glaze.Game.Joined

theorem OnEngine.secure : OnEngine.Secure := OnEngine.secure_of toBoard OnEngine.ordered OnEngine.toSession overBoard
theorem OnEngine.closed : OnEngine.Closed := OnEngine.closed_of OnEngine.secure trialFigures listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies
theorem OnEngine.inNumbers : OnEngine.InNumbers := OnEngine.inNumbers_of OnEngine.closed OnEngine.small
theorem Refused.engineClosed : Refused.EngineClosed := Refused.engineClosed_of OnEngine.closed
theorem Refused.engineInNumbers : Refused.EngineInNumbers := Refused.engineInNumbers_of OnEngine.inNumbers
theorem OnEngine.withSamplers : OnEngine.WithSamplers := OnEngine.withSamplers_of sampledBoard OnEngine.ordered OnEngine.toSession overBoard
theorem OnEngine.withCode : OnEngine.WithCode :=
  OnEngine.withCode_of sampledBoard OnEngine.ordered OnEngine.toSession overBoard trialFigures listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies

end Glaze.Game.Joined
