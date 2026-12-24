import Sylvanite.Proof.Math.Passwords.BridgeCostBase
import Sylvanite.Proof.Math.Passwords.Laws
/-! Pruning does not change a run with a private random function. -/
namespace Sylvanite.Pw
open Final Final.Model
variable {Q : Type} {R : Q → Type} (M : Model Q R) {P G α β : Type} {RP : P → Type} {RG : G → Type} [DecidableEq P]
  [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

theorem runP_prune (c : M.Adv P RP α) : runP M c.prune = runP M c := by
  simp only [runP, Model.run_map', serve, Model.run_sim_prune]

theorem runP_subst_prune (g : ∀ q, M.Adv P RP (RG q)) (c : Comp G RG α) :
    runP M (c.prune.subst g) = runP M (c.subst g) := by
  simp only [runP, Model.run_map', serve, Comp.sim_subst, Model.run_sim_prune]

end Sylvanite.Pw
