import Glaze.Joined.Proof.Draws.Whole
import Glaze.Joined.Proof.Whole.Wired
import Glaze.Joined.Proof.Wire.Main
/-! # Theorem A and Corollary A1 on real messages: the theorems -/
namespace Glaze.Game.Joined.OnEngine.Wire

theorem secure : Secure := secure_of toBoard ordered toSession overBoard
theorem withCode : WithCode := withCode_of sampledBoard ordered toSession overBoard trialFigures listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies
theorem strictWithCode : StrictWithCode := strictWithCode_of withCode

end Glaze.Game.Joined.OnEngine.Wire
