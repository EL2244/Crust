import Glaze.Game.Quantum.Proof.Pool.Circuits
/-! # Glaze's pool against calls in superposition, circuits over the ideal board: the theorems -/
namespace Glaze.Game.Quantum
theorem poolBorn : PoolBorn := Pool.poolBorn
theorem poolSolvers : PoolSolvers := Pool.poolSolvers
theorem poolDepths : PoolDepths := Pool.poolDepths
end Glaze.Game.Quantum
