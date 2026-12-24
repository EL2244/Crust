import Ml87.Glaze.Groups.Proof.Pool.SimTop
import Ml87.Glaze.Groups.Proof.Pool.SimPoolOracles
import Ml87.Glaze.Groups.Proof.Pool.SimPoolIdeal
import Ml87.Glaze.Groups.Proof.Pool.SimJoin
import Ml87.Glaze.Groups.Proof.Pool.SimList
import Ml87.Glaze.Groups.Proof.Pool.SimPool
import Ml87.Glaze.Groups.Proof.Pool.SimCommit
import Ml87.Glaze.Groups.Proof.Pool.SimCommitProve
import Ml87.Glaze.Groups.Proof.Pool.SimScore
import Ml87.Glaze.Groups.Proof.Pool.SimAnswer
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Simulated` for keys on small groups.
/-! # The last hop -/
namespace Glaze.Game.Joined.Hybrid

theorem simulated : Simulated := simulated_of onOracles onIdeal onJoin onToss onPool onCommit onScore onProve onAnswer

end Glaze.Game.Joined.Hybrid
