import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.Sessions.Plan
import Rime.Proof.Figures.Bridge
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Estimates.Strict
open Classical Finset Function Shared.Games Common
theorem row_few : ∀ ρ ∈ rows, ρ.K ≤ 1000 ∧ ρ.n * (ρ.n + 1) ≤ 2 * Rest.Share.work ρ := by decide
end Rime.Estimates.Strict
