import Ml87.Glaze.Groups.Proof.Argument.Agrees
import Ml87.Glaze.Groups.Proof.Argument.Boards
import Ml87.Glaze.Groups.Proof.Argument.Hides
import Ml87.Glaze.Groups.Proof.Argument.Blind
import Ml87.Glaze.Groups.Proof.Relation.Main
import Ml87.Glaze.Groups.Proof.Trials.Main
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Lemma` for keys on small groups.
/-! # Lemma A3 from its parts -/
namespace Glaze.Game.Joined

theorem lemmaA3 : LemmaA3 := Argument.lemmaA3_of (Argument.hides_of Argument.seals Argument.blind keyLifts maskSpread) Argument.boards_hold
  (Argument.agrees_of lifts keyLifts testSound)

end Glaze.Game.Joined
