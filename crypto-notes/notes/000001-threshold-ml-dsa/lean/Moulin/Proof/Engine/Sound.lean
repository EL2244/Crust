import Moulin.Proof.Engine.SoundCore
import Moulin.Proof.Engine.SoundDrawn
import Moulin.Proof.Engine.SoundFirst
import Moulin.Proof.Engine.SoundFlow
import Moulin.Proof.Engine.SoundGood
import Moulin.Proof.Engine.SoundKo
import Moulin.Proof.Engine.SoundOpenFrac
import Moulin.Proof.Engine.SoundOpenProj
import Moulin.Proof.Engine.SoundOpenSub
import Moulin.Proof.Engine.SoundSecond
import Moulin.Proof.Engine.SoundTotal
namespace Moulin.Engine
open Moulin.Engine.Sound

theorem soundness : Soundness :=
  flow fraction (core subtracts projects (reading honestKeys drawnHolds) goodness squaresHold lanesHold)
    firstCoin secondCoin thirdCoin Sound.total drawnHolds
end Moulin.Engine
