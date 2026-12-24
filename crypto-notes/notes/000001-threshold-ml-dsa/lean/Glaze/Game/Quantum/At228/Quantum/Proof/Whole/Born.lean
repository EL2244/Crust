import Glaze.Game.Quantum.At228.Quantum.Statement.Born
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Limits
import Quantum.Proof.RangeGameRule
import Glaze.Game.Quantum.Proof.Whole.Born
/-! # The layers joined: Born's rule for the solvers -/
namespace Glaze.Game.At228.Quantum.Whole
export Glaze.Game.Quantum.Whole (pr_within)
end Glaze.Game.At228.Quantum.Whole
noncomputable section
namespace Glaze.Game.At228.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum

theorem solverBorn : SolverBorn := by
  intro Γ n Qr C U j Z V _ ν 𝒜 q d h M fit tame sub cnt J pre last e i he L E
  refine ⟨_root_.Quantum.Lifting.advantages.2.1 _ _ _ _, fun T => ?_⟩
  have w := (wholeSolvers Γ n Qr C U j Z V ν 𝒜 q d h M fit tame sub cnt J Prop pre last e he).2.1
  unfold wholeCircuit
  exact pr_within T ((stacked n Qr C 𝒜).through L) w i
end Glaze.Game.At228.Quantum.Whole
