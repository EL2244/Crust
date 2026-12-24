import Glaze.Joined.Proof.Argument.Agrees
import Glaze.Joined.Proof.Argument.Boards
import Glaze.Joined.Proof.Argument.Hides
import Glaze.Joined.Proof.Argument.Blind
import Glaze.Joined.Proof.Relation.Main
import Glaze.Joined.Proof.Trials.Main
/-! # Lemma A3 from its parts -/
namespace Glaze.Game.Joined

theorem lemmaA3 : LemmaA3 := Argument.lemmaA3_of (Argument.hides_of Argument.seals Argument.blind keyLifts maskSpread) Argument.boards_hold
  (Argument.agrees_of lifts keyLifts testSound)

end Glaze.Game.Joined
