import JointTest.Quantum.Proof.Assembled
/-! # The game on attempts against calls of the hash in superposition: the theorems -/
namespace JointTest.Quantum
theorem forges : Forges := Proof.forges
theorem fails : Fails := Proof.fails
theorem met : Met := Proof.met
theorem played : Played := Proof.played
theorem solvers : Solvers := Proof.solvers
theorem assembled : Assembled := Proof.assembled
theorem sizes : Sizes := Proof.sizes
end JointTest.Quantum
