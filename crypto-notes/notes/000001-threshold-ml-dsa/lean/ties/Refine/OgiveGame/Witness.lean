import Refine.OgiveGame.Main
import Refine.OgiveGame.Proof.Readable
import Refine.OgiveGame.Witness.Wider
/-! # Witnesses and controls -/
namespace Refine.Ogive.Play
theorem readable : Readable := Reading.readable_of sameRows sameDraws sameCovers
theorem fits : Fitting := fitting
theorem canWin : CanWin := Lives.canWin
theorem wider : Three.Wider := Lives.wider
theorem threePlayed : Three.Played := Lives.played₃
theorem pairsPlayed : Pairs.Played := Lives.played₂
end Refine.Ogive.Play
