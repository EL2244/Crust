import Glaze.Joined.Proof.Pool.SimTop
import Glaze.Joined.Proof.Pool.SimPoolOracles
import Glaze.Joined.Proof.Pool.SimPoolIdeal
import Glaze.Joined.Proof.Pool.SimJoin
import Glaze.Joined.Proof.Pool.SimList
import Glaze.Joined.Proof.Pool.SimPool
import Glaze.Joined.Proof.Pool.SimCommit
import Glaze.Joined.Proof.Pool.SimCommitProve
import Glaze.Joined.Proof.Pool.SimScore
import Glaze.Joined.Proof.Pool.SimAnswer
/-! # The last hop -/
namespace Glaze.Game.Joined.Hybrid

theorem simulated : Simulated := simulated_of onOracles onIdeal onJoin onToss onPool onCommit onScore onProve onAnswer

end Glaze.Game.Joined.Hybrid
