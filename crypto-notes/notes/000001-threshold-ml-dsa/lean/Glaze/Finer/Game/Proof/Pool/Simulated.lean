import Glaze.Finer.Game.Proof.Pool.SimTop
import Glaze.Finer.Game.Proof.Pool.SimPoolOracles
import Glaze.Finer.Game.Proof.Pool.SimJoin
import Glaze.Finer.Game.Proof.Pool.SimList
import Glaze.Finer.Game.Proof.Pool.SimPool
import Glaze.Finer.Game.Proof.Pool.SimCommit
import Glaze.Finer.Game.Proof.Pool.SimCommitProve
import Glaze.Finer.Game.Proof.Pool.SimScore
import Glaze.Finer.Game.Proof.Pool.SimAnswer
-- A copy of `Glaze.Game.Proof.Pool.Simulated` for cells of 11 bits and more signers.
/-! # The last hop -/
namespace Glaze.Game.Hybrid

theorem simulated : Simulated := simulated_of onOracles onJoin onList onPool onCommit onScore onProve onAnswer

end Glaze.Game.Hybrid
