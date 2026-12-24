import Glaze.Game.Proof.Sessions.Join
import Glaze.Game.Proof.Sessions.Middle
import Glaze.Game.Proof.Sessions.Split
import Glaze.Game.Proof.Sessions.Lift
import Glaze.Game.Proof.Sessions.Collides
import Glaze.Game.Proof.Sessions.Long
import Glaze.Game.Proof.Sessions.Filled
import Glaze.Game.Proof.Sessions.CountsStage
import Glaze.Game.Proof.Sessions.Hidden
import Glaze.Game.Proof.Sessions.Plain
import Glaze.Game.Proof.Sessions.SaneCommit
import Glaze.Game.Proof.Sessions.SaneReveal
import Glaze.Game.Proof.Sessions.Score
import Glaze.Game.Proof.Sessions.ScoreTie
import Glaze.Game.Proof.Sessions.AnswerTie
import Glaze.Game.Proof.Sessions.TieLight
import Glaze.Game.Proof.Sessions.TieCommit
import Glaze.Game.Proof.Sessions.TieReveal
import Glaze.Game.Proof.Sessions.TieProve
import Glaze.Game.Proof.Sessions.TieJoin
/-! # Sessions reduce to the game on attempts -/
namespace Glaze.Game
open Sess

theorem filled : Filled := filled_holds
theorem calling : Calling := Sess.calling
theorem sessions : Sessions :=
  sessions_of split lift collides long counting (middle_of
    (fun m h => by interval_cases m; exacts [saneAt0, saneAt1, saneAt2, saneAt3, saneAt4, saneAt5, saneAt6, saneAt7])
    fun m h => by
      interval_cases m
      exacts [tieAt0, tieAt1, tieAt2, tieAt3, tieAt4, tieAt5_of saneAt0 saneAt1 tieAt0 tieAt1, tieAt6, tieAt7])
    late Sess.hidden plain_holds

end Glaze.Game
