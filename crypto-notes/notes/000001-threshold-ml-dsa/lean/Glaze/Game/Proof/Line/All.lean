import Glaze.Game.Proof.Line.Top
import Glaze.Game.Proof.Line.RoundNear
import Glaze.Game.Proof.Line.RoundCode
import Glaze.Game.Proof.Line.NormalLaw
import Glaze.Game.Proof.Line.LongLaw
import Glaze.Game.Proof.Line.NormalCode
import Glaze.Game.Proof.Line.Words
import Glaze.Game.Proof.Line.Robust
import Glaze.Game.Proof.Line.WordsCode
import Glaze.Game.Proof.Line.ChainStart
import Glaze.Game.Proof.Line.ChainNear
import Glaze.Game.Proof.Line.CodeChain
import Glaze.Game.Proof.Line.Shape
import Glaze.Game.Proof.Line.TurnedCode
import Glaze.Game.Proof.Line.SteadyRare
import Glaze.Game.Proof.Line.TurnedNear
import Glaze.Game.Proof.Line.SpecTwist
import Glaze.Game.Proof.Line.TwistNear
import Glaze.Game.Proof.Line.Score
import Glaze.Game.Proof.Line.Radius
import Glaze.Game.Proof.Line.Cos
import Glaze.Game.Proof.Line.Free
import Glaze.Game.Proof.Line.FreeCode
import Glaze.Game.Proof.Line.PointNear
import Glaze.Game.Proof.Line.PartNear
import Glaze.Game.Proof.Line.PointCode
import Glaze.Game.Proof.Line.PartCode
import Glaze.Game.Proof.Line.Leaning
import Glaze.Game.Proof.Line.ScoresCode
/-! # The parts, joined -/
namespace Glaze.Game.Line

theorem law : RoundNear := roundNear pointNear (partNear massNear) (scoresNear normalNear (freeNear radiusNear cosNear ditherNear))
  (turnedNear startNear (chainNear wordsNear) shapeNear vectorNear longNear (steadyRare tiltBounded robustRare)) twistNear
theorem made : RoundCode := roundCode massNear massCode slopeCode partCode pointCode (scoresCode normalCode (freeCode ditherCode))
  (turnedCode massNear normalCode longCode startCode (chainCode wordsCode signCode) staysCode (scoreCode vectorCode slopeCode)) twistCode
  (scoreCode vectorCode slopeCode)

end Glaze.Game.Line
