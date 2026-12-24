import Glaze.Game.Proof.Pool.SimTop
import Glaze.Game.Proof.Pool.SimPoolOracles
import Glaze.Game.Proof.Pool.SimJoin
import Glaze.Game.Proof.Pool.SimList
import Glaze.Game.Proof.Pool.SimPool
import Glaze.Game.Proof.Pool.SimCommit
import Glaze.Game.Proof.Pool.SimCommitProve
import Glaze.Game.Proof.Pool.SimScore
import Glaze.Game.Proof.Pool.SimAnswer
/-! # The last hop -/
namespace Glaze.Game.Hybrid

theorem simulated : Simulated := simulated_of onOracles onJoin onList onPool onCommit onScore onProve onAnswer

end Glaze.Game.Hybrid
