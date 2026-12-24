import Ml87.Glaze.Joined.Proof.Pool.SimTop
import Ml87.Glaze.Joined.Proof.Pool.SimPoolOracles
import Ml87.Glaze.Joined.Proof.Pool.SimPoolIdeal
import Ml87.Glaze.Joined.Proof.Pool.SimJoin
import Ml87.Glaze.Joined.Proof.Pool.SimList
import Ml87.Glaze.Joined.Proof.Pool.SimPool
import Ml87.Glaze.Joined.Proof.Pool.SimCommit
import Ml87.Glaze.Joined.Proof.Pool.SimCommitProve
import Ml87.Glaze.Joined.Proof.Pool.SimScore
import Ml87.Glaze.Joined.Proof.Pool.SimAnswer
-- A copy of `Glaze.Joined.Proof.Pool.Simulated` at the constants of ML-DSA-87.
/-! # The last hop -/
namespace Glaze.Game.Joined.Hybrid

theorem simulated : Simulated := simulated_of onOracles onIdeal onJoin onToss onPool onCommit onScore onProve onAnswer

end Glaze.Game.Joined.Hybrid
