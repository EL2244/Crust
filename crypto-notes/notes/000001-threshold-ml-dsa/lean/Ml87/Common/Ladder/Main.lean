import Ml87.Common.Ladder.Proof.Verify
import Ml87.Common.Ladder.Proof.Forgery
import Ml87.Common.Ladder.Proof.LowPart
import Ml87.Common.Ladder.Proof.Each
import Ml87.Common.Ladder.Proof.Ring
import Ml87.Common.Ladder.Statement.Forgery
import Ml87.Common.Tools.Mean
import Ml87.Common.Ladder.Statement.Convolve
import Ml87.Common.Tools.Ring
import Ml87.Common.Tools.Norm
import Ml87.Common.Ladder.Proof.PlantGap
import Ml87.Common.Tools.Calls
import Ml87.Common.Ladder.Proof.Convolve
import Ml87.Common.Ladder.Proof.Deconvolve
import Ml87.Common.Tools.Ratio
import Ml87.Common.Ladder.Proof.Gaussians
import Ml87.Common.Ladder.Proof.Wide
import Ml87.Common.Ladder.Proof.Law
import Ml87.Common.Hardness
import Ml87.Common.Tools.GaussFraction
import Common.Tools.ChallengeUniform
import Common.Tools.ChallengeCountAll
import Ml87.Common.Tools.StatDist
import Ml87.Common.Dist
import Ml87.Common.Regularity.Statement
import Ml87.Common.Tools.Law
import Ml87.Common.Ladder.Proof.StockLaw
import Ml87.Common.Tools.GaussVec
import Ml87.Common.HintMlwe.Proof.Covariance
import Common.Tools.ChallengeRoots
import Ml87.Common.Tools.ChallengePsd
import Ml87.Common.Ladder.Statement.Plant
import Ml87.Common.Tools.StatDistBind
import Ml87.Common.Tools.OracleTable
import Common.Hops.Gains
import Ml87.Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.PassTop
import Common.OracleGames.Proof.Chains
-- A copy of `Common.Ladder.Main` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The steps of the ladder of assumptions -/
namespace Common.Ladder.Main

/-- The distance of a planted key from a uniform one is under 2^-190 per key for a uniform matrix, and is an assumption on a fixed ExpandA. -/
theorem plantedSize : PlantedSize := Ladder.plantedSize
end Common.Ladder.Main
