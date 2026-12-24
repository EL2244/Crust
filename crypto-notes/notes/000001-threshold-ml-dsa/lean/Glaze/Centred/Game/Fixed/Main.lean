import Glaze.Centred.Game.Proof.Fixed.Join
import Glaze.Centred.Game.Proof.Fixed.Tools
import Glaze.Centred.Game.Proof.Fixed.Factor
import Glaze.Centred.Game.Proof.Fixed.Compose
import Glaze.Centred.Game.Proof.Fixed.Copy
import Glaze.Centred.Game.Proof.Fixed.DirectionPart
import Glaze.Centred.Game.Proof.Fixed.Radius
import Glaze.Centred.Game.Proof.Fixed.NormalCells
import Glaze.Centred.Game.Proof.Fixed.Score
import Glaze.Centred.Game.Proof.Fixed.ShortRare
import Glaze.Centred.Game.Proof.Fixed.DeepRare
import Glaze.Centred.Game.Proof.Fixed.KeyPart
import Glaze.Centred.Game.Proof.Fixed.RegularRare
import Glaze.Centred.Game.Proof.Fixed.Sharp
import Glaze.Centred.Game.Proof.Fixed.LatentProgram
import Glaze.Centred.Game.Proof.Fixed.ScoreProgram
import Glaze.Centred.Game.Proof.Fixed.Centre
import Glaze.Centred.Game.Proof.Fixed.Base
import Glaze.Centred.Game.Proof.Fixed.Widths
import Glaze.Centred.Game.Witness.Fixed
-- A copy of `Glaze.Game.Fixed.Main` for lists of rows, files and three widths.
/-! # Glaze with samplers in fixed point: the theorems -/
namespace Glaze.Game.Fixed.Main

theorem redrawn : Redrawn := redrawn_of factors copies composes
theorem copies : Copies := Fixed.copies
theorem recastCounts : RecastCounts := Fixed.recastCounts
theorem zeroRadiusFar : ZeroRadiusFar := Witness.zeroRadiusFar
theorem priced : Priced := priced_of chains (directionPart_of normalCells shortRare deepRare swaps second) (radiusPart_of second)
  (scorePart_of normalCells) keyPart regularRare
theorem priceFigures : PriceFigures := Fixed.priceFigures
theorem programsMeet : ProgramsMeet := programsMeet_of normalCells latentProgram scoreProgram centreProgram baseProgram
theorem sharpExists : SharpExists := Fixed.sharpExists
theorem twoWidthsMiss : TwoWidthsMiss := Fixed.twoWidthsMiss
theorem sampled : Sampled := sampled_of redrawn priced

end Glaze.Game.Fixed.Main
