import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Model.Reduction
noncomputable section
namespace Moulin.Proof.Chain
open Shared.Games Common Moulin.Proof.Box
/-- At most 16 programmed points for each attempt. -/
def Written (C : Caps) (set : Cover) : Prop := {y | set y ≠ none}.encard ≤ (16 * C.opens : ℕ)
end Moulin.Proof.Chain
