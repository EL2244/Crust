import Glaze.Finer.Game.Proof.Sessions.Join
import Glaze.Finer.Game.Proof.Sessions.Middle
import Glaze.Finer.Game.Proof.Sessions.Split
import Glaze.Finer.Game.Proof.Sessions.Lift
import Glaze.Finer.Game.Proof.Sessions.Collides
import Glaze.Finer.Game.Proof.Sessions.Long
import Glaze.Finer.Game.Proof.Sessions.Filled
import Glaze.Finer.Game.Proof.Sessions.CountsStage
import Glaze.Finer.Game.Proof.Sessions.Hidden
import Glaze.Finer.Game.Proof.Sessions.Plain
import Glaze.Finer.Game.Proof.Sessions.SaneCommit
import Glaze.Finer.Game.Proof.Sessions.SaneReveal
import Glaze.Finer.Game.Proof.Sessions.Score
import Glaze.Finer.Game.Proof.Sessions.ScoreTie
import Glaze.Finer.Game.Proof.Sessions.AnswerTie
import Glaze.Finer.Game.Proof.Sessions.TieLight
import Glaze.Finer.Game.Proof.Sessions.TieCommit
import Glaze.Finer.Game.Proof.Sessions.TieReveal
import Glaze.Finer.Game.Proof.Sessions.TieProve
import Glaze.Finer.Game.Proof.Sessions.TieJoin
-- A copy of `Glaze.Game.Proof.Sessions.Top` for cells of 11 bits and more signers.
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
