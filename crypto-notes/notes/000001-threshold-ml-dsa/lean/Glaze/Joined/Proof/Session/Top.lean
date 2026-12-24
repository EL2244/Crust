import Glaze.Joined.Proof.Session.Join
import Glaze.Joined.Proof.Session.Middle
import Glaze.Joined.Proof.Session.Split
import Glaze.Joined.Proof.Session.Lift
import Glaze.Joined.Proof.Session.Collides
import Glaze.Joined.Proof.Session.Offs
import Glaze.Joined.Proof.Session.Filled
import Glaze.Joined.Proof.Session.CountsStage
import Glaze.Joined.Proof.Session.Hidden
import Glaze.Joined.Proof.Session.Plain
import Glaze.Joined.Proof.Session.SaneCommit
import Glaze.Joined.Proof.Session.SaneReveal
import Glaze.Joined.Proof.Session.ScoreTie
import Glaze.Joined.Proof.Session.AnswerTie
import Glaze.Joined.Proof.Session.TieLight
import Glaze.Joined.Proof.Session.TieCommit
import Glaze.Joined.Proof.Session.TieReveal
import Glaze.Joined.Proof.Session.TieProve
import Glaze.Joined.Proof.Session.TieJoin
/-! # Sessions reduce to the game on blocks -/
namespace Glaze.Game.Joined
open Sess

theorem filled : Filled := filled_holds
theorem calling : Calling := Sess.calling
theorem reduced : Reduced :=
  sessions_of split lift collides offs counting (middle_of
    (fun m h => by interval_cases m; exacts [saneAt0, saneAt1, saneAt2, saneAt3, saneAt4, saneAt5, saneAt6, saneAt7])
    fun m h => by
      interval_cases m
      exacts [tieAt0, tieAt1, tieAt2, tieAt3, tieAt4, tieAt5, tieAt6, tieAt7])
    Sess.late Sess.hidden plain_holds

end Glaze.Game.Joined
