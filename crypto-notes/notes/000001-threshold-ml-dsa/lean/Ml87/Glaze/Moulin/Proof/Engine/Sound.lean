import Ml87.Glaze.Moulin.Proof.Engine.SoundCore
import Ml87.Glaze.Moulin.Proof.Engine.SoundDrawn
import Ml87.Glaze.Moulin.Proof.Engine.SoundFirst
import Ml87.Glaze.Moulin.Proof.Engine.SoundFlow
import Ml87.Glaze.Moulin.Proof.Engine.SoundGood
import Ml87.Glaze.Moulin.Proof.Engine.SoundKo
import Ml87.Glaze.Moulin.Proof.Engine.SoundOpenFrac
import Ml87.Glaze.Moulin.Proof.Engine.SoundOpenProj
import Ml87.Glaze.Moulin.Proof.Engine.SoundOpenSub
import Ml87.Glaze.Moulin.Proof.Engine.SoundSecond
import Ml87.Glaze.Moulin.Proof.Engine.SoundTotal
-- A copy of `Moulin.Proof.Engine.Sound`, cut to what is used here, with no constant changed.
namespace Moulin.Engine
open Moulin.Engine.Sound

theorem soundness : Soundness :=
  flow fraction (core subtracts projects (reading honestKeys drawnHolds) goodness squaresHold lanesHold)
    firstCoin secondCoin thirdCoin Sound.total drawnHolds
end Moulin.Engine
