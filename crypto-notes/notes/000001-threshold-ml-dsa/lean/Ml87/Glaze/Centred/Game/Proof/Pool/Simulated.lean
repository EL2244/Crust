import Ml87.Glaze.Centred.Game.Proof.Pool.SimTop
import Ml87.Glaze.Centred.Game.Proof.Pool.SimPoolOracles
import Ml87.Glaze.Centred.Game.Proof.Pool.SimJoin
import Ml87.Glaze.Centred.Game.Proof.Pool.SimList
import Ml87.Glaze.Centred.Game.Proof.Pool.SimPool
import Ml87.Glaze.Centred.Game.Proof.Pool.SimCommit
import Ml87.Glaze.Centred.Game.Proof.Pool.SimCommitProve
import Ml87.Glaze.Centred.Game.Proof.Pool.SimScore
import Ml87.Glaze.Centred.Game.Proof.Pool.SimAnswer
-- A copy of `Glaze.Centred.Game.Proof.Pool.Simulated` at the constants of ML-DSA-87.
/-! # The last hop -/
namespace Glaze.Game.Hybrid

theorem simulated : Simulated := simulated_of onOracles onJoin onList onPool onCommit onScore onProve onAnswer

end Glaze.Game.Hybrid
