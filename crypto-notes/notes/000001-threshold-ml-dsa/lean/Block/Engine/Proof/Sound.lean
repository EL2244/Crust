import Block.Engine.Proof.SoundCore
import Block.Engine.Proof.SoundDrawn
import Block.Engine.Proof.SoundFirst
import Block.Engine.Proof.SoundFlow
import Block.Engine.Proof.SoundGood
import Block.Engine.Proof.SoundKo
import Block.Engine.Proof.SoundOpenFrac
import Block.Engine.Proof.SoundOpenProj
import Block.Engine.Proof.SoundOpenSub
import Block.Engine.Proof.SoundSecond
import Moulin.Proof.Engine.SoundTotal
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.total)
open MoulinBlock.Engine.Sound

theorem soundness : Soundness :=
  flow fraction (core subtracts projects (reading honestKeys drawnHolds) goodness squaresHold lanesHold)
    firstCoin secondCoin thirdCoin Sound.total drawnHolds
end MoulinBlock.Engine
