import Glaze.Game.Proof.Fixed.Join
import Glaze.Game.Quantum.At228.Proof.Fixed.Plan
import Glaze.Game.Quantum.At228.Proof.Fixed.Top
import Glaze.Game.Proof.Fixed.Tools
import Glaze.Game.Quantum.At228.Proof.Fixed.Factor
import Glaze.Game.Proof.Fixed.Compose
import Glaze.Game.Quantum.At228.Proof.Fixed.Copy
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
import Glaze.Game.Quantum.At228.Whole.Main
import Glaze.Game.Fixed.Main
/-! # Glaze with samplers in fixed point: the theorems -/
namespace Glaze.Game.At228.Fixed
export Glaze.Game.Fixed (composes)
end Glaze.Game.At228.Fixed
namespace Glaze.Game.At228.Fixed.Main
export Glaze.Game.Fixed.Main (priced)
end Glaze.Game.At228.Fixed.Main
namespace Glaze.Game.At228.Fixed.Main

theorem redrawn : Redrawn := redrawn_of factors copies composes
theorem copies : Copies := Fixed.copies
theorem recastCounts : RecastCounts := Fixed.recastCounts
theorem sampled : Sampled := sampled_of redrawn priced
theorem sampledUnforgeable : SampledUnforgeable := sampledUnforgeable_of sampled Whole.unforgeable
theorem sampledPrinted : SampledPrinted := sampledPrinted_of sampled Whole.printed

end Glaze.Game.At228.Fixed.Main
