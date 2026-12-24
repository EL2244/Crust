import Ml87.Glaze.Game.Proof.Fixed.Join
import Ml87.Glaze.Game.Proof.Fixed.Tools
import Ml87.Glaze.Game.Proof.Fixed.Factor
import Ml87.Glaze.Game.Proof.Fixed.Compose
import Ml87.Glaze.Game.Proof.Fixed.Copy
import Ml87.Glaze.Game.Proof.Fixed.DirectionPart
import Ml87.Glaze.Game.Proof.Fixed.Radius
import Ml87.Glaze.Game.Proof.Fixed.NormalCells
import Ml87.Glaze.Game.Proof.Fixed.Score
import Ml87.Glaze.Game.Proof.Fixed.ShortRare
import Ml87.Glaze.Game.Proof.Fixed.DeepRare
import Ml87.Glaze.Game.Proof.Fixed.KeyPart
import Ml87.Glaze.Game.Proof.Fixed.RegularRare
import Ml87.Glaze.Game.Proof.Fixed.Sharp
import Ml87.Glaze.Game.Proof.Fixed.LatentProgram
import Ml87.Glaze.Game.Proof.Fixed.ScoreProgram
import Ml87.Glaze.Game.Proof.Fixed.Centre
import Ml87.Glaze.Game.Proof.Fixed.Base
import Ml87.Glaze.Game.Witness.Fixed
-- A copy of `Glaze.Game.Fixed.Main` at the constants of ML-DSA-87.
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
theorem sampled : Sampled := sampled_of redrawn priced

end Glaze.Game.Fixed.Main
