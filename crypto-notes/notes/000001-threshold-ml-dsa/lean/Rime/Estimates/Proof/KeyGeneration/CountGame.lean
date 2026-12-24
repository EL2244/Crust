import Common.Hops.Proof.Eval
import Rime.Estimates.Proof.KeyGeneration.CountTac
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Keygen
open Classical Finset Function Shared.Games Common
variable {Q : Type} {R : Q → Type}
theorem cost_pointOf {hash : Bytes → Prog Q R Out} (h : ∀ y, Cost (hash y) 1) (k : PK) (msg y : Bytes) :
    Cost (pointOf hash k msg y) 7 := by
  unfold pointOf verify recompute digest; apply Cost.le
  repeat' first
    | with_reducible first
      | exact h _ | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM | apply costO_forM
    | intro _ | dsimp only | split
  omega
end Rime.Estimates.Keygen
