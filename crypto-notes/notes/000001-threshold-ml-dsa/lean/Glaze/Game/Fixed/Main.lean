import Glaze.Game.Proof.Fixed.Join
import Glaze.Game.Proof.Fixed.Tools
import Glaze.Game.Proof.Fixed.Factor
import Glaze.Game.Proof.Fixed.Compose
import Glaze.Game.Proof.Fixed.Copy
import Glaze.Game.Proof.Fixed.DirectionPart
import Glaze.Game.Proof.Fixed.Radius
import Glaze.Game.Proof.Fixed.NormalCells
import Glaze.Game.Proof.Fixed.Score
import Glaze.Game.Proof.Fixed.ShortRare
import Glaze.Game.Proof.Fixed.DeepRare
import Glaze.Game.Proof.Fixed.KeyPart
import Glaze.Game.Proof.Fixed.RegularRare
import Glaze.Game.Proof.Fixed.Sharp
import Glaze.Game.Proof.Fixed.LatentProgram
import Glaze.Game.Proof.Fixed.ScoreProgram
import Glaze.Game.Proof.Fixed.Centre
import Glaze.Game.Proof.Fixed.Base
import Glaze.Game.Witness.Fixed
import Glaze.Game.Whole.Main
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
theorem sampledUnforgeable : SampledUnforgeable := sampledUnforgeable_of sampled Whole.unforgeable
theorem sampledPrinted : SampledPrinted := sampledPrinted_of sampled Whole.printed

end Glaze.Game.Fixed.Main
