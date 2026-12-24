import Glaze.Finer.Game.Proof.Fixed.Join
import Glaze.Finer.Game.Proof.Fixed.Tools
import Glaze.Finer.Game.Proof.Fixed.Factor
import Glaze.Finer.Game.Proof.Fixed.Compose
import Glaze.Finer.Game.Proof.Fixed.Copy
import Glaze.Finer.Game.Proof.Fixed.DirectionPart
import Glaze.Finer.Game.Proof.Fixed.Radius
import Glaze.Finer.Game.Proof.Fixed.NormalCells
import Glaze.Finer.Game.Proof.Fixed.Score
import Glaze.Finer.Game.Proof.Fixed.ShortRare
import Glaze.Finer.Game.Proof.Fixed.DeepRare
import Glaze.Finer.Game.Proof.Fixed.KeyPart
import Glaze.Finer.Game.Proof.Fixed.RegularRare
import Glaze.Finer.Game.Proof.Fixed.Sharp
import Glaze.Finer.Game.Proof.Fixed.LatentProgram
import Glaze.Finer.Game.Proof.Fixed.ScoreProgram
import Glaze.Finer.Game.Proof.Fixed.Centre
import Glaze.Finer.Game.Proof.Fixed.Base
import Glaze.Finer.Game.Witness.Fixed
-- A copy of `Glaze.Game.Fixed.Main` for cells of 11 bits and more signers.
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
