import Glaze.Centred.Game.Proof.Pool.SimTop
import Glaze.Centred.Game.Proof.Pool.SimPoolOracles
import Glaze.Centred.Game.Proof.Pool.SimJoin
import Glaze.Centred.Game.Proof.Pool.SimList
import Glaze.Centred.Game.Proof.Pool.SimPool
import Glaze.Centred.Game.Proof.Pool.SimCommit
import Glaze.Centred.Game.Proof.Pool.SimCommitProve
import Glaze.Centred.Game.Proof.Pool.SimScore
import Glaze.Centred.Game.Proof.Pool.SimAnswer
-- A copy of `Glaze.Game.Proof.Pool.Simulated` for lists of rows, files and three widths.
/-! # The last hop -/
namespace Glaze.Game.Hybrid

theorem simulated : Simulated := simulated_of onOracles onJoin onList onPool onCommit onScore onProve onAnswer

end Glaze.Game.Hybrid
