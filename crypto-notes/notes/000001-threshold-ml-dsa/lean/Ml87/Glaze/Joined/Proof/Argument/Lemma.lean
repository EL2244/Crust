import Ml87.Glaze.Joined.Proof.Argument.Agrees
import Ml87.Glaze.Joined.Proof.Argument.Boards
import Ml87.Glaze.Joined.Proof.Argument.Hides
import Ml87.Glaze.Joined.Proof.Argument.Blind
import Ml87.Glaze.Joined.Proof.Relation.Main
import Ml87.Glaze.Joined.Proof.Trials.Main
-- A copy of `Glaze.Joined.Proof.Argument.Lemma` at the constants of ML-DSA-87.
/-! # Lemma A3 from its parts -/
namespace Glaze.Game.Joined

theorem lemmaA3 : LemmaA3 := Argument.lemmaA3_of (Argument.hides_of Argument.seals Argument.blind keyLifts maskSpread) Argument.boards_hold
  (Argument.agrees_of lifts keyLifts testSound)

end Glaze.Game.Joined
