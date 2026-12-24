import Ml87.Glaze.Groups.Proof.Session.Join
import Ml87.Glaze.Groups.Proof.Session.Middle
import Ml87.Glaze.Groups.Proof.Session.Split
import Ml87.Glaze.Groups.Proof.Session.Lift
import Ml87.Glaze.Groups.Proof.Session.Collides
import Ml87.Glaze.Groups.Proof.Session.Offs
import Ml87.Glaze.Groups.Proof.Session.Filled
import Ml87.Glaze.Groups.Proof.Session.CountsStage
import Ml87.Glaze.Groups.Proof.Session.Hidden
import Ml87.Glaze.Groups.Proof.Session.Plain
import Ml87.Glaze.Groups.Proof.Session.SaneCommit
import Ml87.Glaze.Groups.Proof.Session.SaneReveal
import Ml87.Glaze.Groups.Proof.Session.ScoreTie
import Ml87.Glaze.Groups.Proof.Session.AnswerTie
import Ml87.Glaze.Groups.Proof.Session.TieLight
import Ml87.Glaze.Groups.Proof.Session.TieCommit
import Ml87.Glaze.Groups.Proof.Session.TieReveal
import Ml87.Glaze.Groups.Proof.Session.TieProve
import Ml87.Glaze.Groups.Proof.Session.TieJoin
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Top` for keys on small groups.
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
