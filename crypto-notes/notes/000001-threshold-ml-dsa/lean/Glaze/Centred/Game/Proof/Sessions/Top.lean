import Glaze.Centred.Game.Proof.Sessions.Join
import Glaze.Centred.Game.Proof.Sessions.Middle
import Glaze.Centred.Game.Proof.Sessions.Split
import Glaze.Centred.Game.Proof.Sessions.Lift
import Glaze.Centred.Game.Proof.Sessions.Collides
import Glaze.Centred.Game.Proof.Sessions.Long
import Glaze.Centred.Game.Proof.Sessions.Filled
import Glaze.Centred.Game.Proof.Sessions.CountsStage
import Glaze.Centred.Game.Proof.Sessions.Hidden
import Glaze.Centred.Game.Proof.Sessions.Plain
import Glaze.Centred.Game.Proof.Sessions.SaneCommit
import Glaze.Centred.Game.Proof.Sessions.SaneReveal
import Glaze.Centred.Game.Proof.Sessions.Score
import Glaze.Centred.Game.Proof.Sessions.ScoreTie
import Glaze.Centred.Game.Proof.Sessions.AnswerTie
import Glaze.Centred.Game.Proof.Sessions.TieLight
import Glaze.Centred.Game.Proof.Sessions.TieCommit
import Glaze.Centred.Game.Proof.Sessions.TieReveal
import Glaze.Centred.Game.Proof.Sessions.TieProve
import Glaze.Centred.Game.Proof.Sessions.TieJoin
-- A copy of `Glaze.Game.Proof.Sessions.Top` for lists of rows, files and three widths.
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
