import Ogive.Proof.Integers.All
import Ogive.Proof.Integers.Widths
import Ogive.Proof.Plan.Integers
import Ogive.Proof.Rows.Closed
import Ogive.Proof.Rows.Outer
import Ogive.Proof.Rows.Tabled
import Ogive.Proof.Rows.Figures
import Ogive.Proof.Rows.Fit
import Ogive.Proof.Rows.Three
import Ogive.Proof.Rows.VectorsTie
import Ogive.Proof.Rows.VectorsCount
/-! # The claims on the rows -/
namespace Ogive.Ints

theorem claims : Claims := claims_of padSize noiseLe mixture excess weights heights often closed outer losses toProgram toCount toScored toGrids
  toDrawn toTabled toFigures toFit toSampled toThree toPairs
theorem rowsFit : Three.RowsFit := claims.fit
theorem bitsLost : Three.BitsLost := claims.lost
theorem atLevel : Three.AtLevel := atLevel_of (toFigures (toTabled closed outer))
theorem three_inNumbers : Three.Unforgeable → Three.InNumbers := claims.three
end Ogive.Ints
