import Ml87.Glaze.Centred.Game.Proof.Sessions.Join
import Ml87.Glaze.Centred.Game.Proof.Sessions.Middle
import Ml87.Glaze.Centred.Game.Proof.Sessions.Split
import Ml87.Glaze.Centred.Game.Proof.Sessions.Lift
import Ml87.Glaze.Centred.Game.Proof.Sessions.Collides
import Ml87.Glaze.Centred.Game.Proof.Sessions.Long
import Ml87.Glaze.Centred.Game.Proof.Sessions.Filled
import Ml87.Glaze.Centred.Game.Proof.Sessions.CountsStage
import Ml87.Glaze.Centred.Game.Proof.Sessions.Hidden
import Ml87.Glaze.Centred.Game.Proof.Sessions.Plain
import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneCommit
import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneReveal
import Ml87.Glaze.Centred.Game.Proof.Sessions.Score
import Ml87.Glaze.Centred.Game.Proof.Sessions.ScoreTie
import Ml87.Glaze.Centred.Game.Proof.Sessions.AnswerTie
import Ml87.Glaze.Centred.Game.Proof.Sessions.TieLight
import Ml87.Glaze.Centred.Game.Proof.Sessions.TieCommit
import Ml87.Glaze.Centred.Game.Proof.Sessions.TieReveal
import Ml87.Glaze.Centred.Game.Proof.Sessions.TieProve
import Ml87.Glaze.Centred.Game.Proof.Sessions.TieJoin
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Top` at the constants of ML-DSA-87.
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
