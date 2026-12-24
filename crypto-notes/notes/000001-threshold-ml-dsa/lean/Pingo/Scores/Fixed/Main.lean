import Pingo.Scores.Proof.Fixed.Join
import Pingo.Scores.Proof.Fixed.Centre
import Pingo.Scores.Proof.Fixed.Direction
import Pingo.Scores.Proof.Fixed.Radius
import Pingo.Scores.Proof.Fixed.Score
import Pingo.Scores.Proof.Fixed.Sharp
import JointTest.Redraw.Main

/-! # The integer programs: the theorems -/
namespace Pingo.Scores
open Fixed

theorem scorePriceHolds : ScorePrice := scorePrice
theorem priced : Priced := priced_of JointTest.noncePrice scorePrice
theorem programsMeet : ProgramsMeet :=
  programsMeet_of directionPart radiusPart turnPart keepPart basePart centrePart unitsPart sharpBase
theorem fixedDraws : FixedDraws := fixedDraws_of JointTest.redraws priced programsMeet

end Pingo.Scores
