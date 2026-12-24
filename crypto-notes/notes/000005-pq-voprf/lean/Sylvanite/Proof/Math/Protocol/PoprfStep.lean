import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Proof.Math.Oracle.Loops
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-! Programs lifted from the client-proof or key-proof oracle cost nothing under weights that vanish on the proof oracles. -/
open ENNReal
namespace Sylvanite.Suite.Poprf
open Sylvanite.Comp Privacy
variable {S : Suite} {sk : S.ServerKey} {ε₁ : ℝ≥0∞}
theorem cost_liftCl {w : S.Q → ℕ} (hw : ∀ q, w (.inr q) = 0) {α} (c : Comp S.cl.Q S.cl.R α) :
    (liftCl c).Cost w 0 := Cost.subst (fun q => (hw (.inl q)) ▸ Cost.ask _) (Cost.zero c)
theorem cost_liftPk {w : S.Q → ℕ} (hw : ∀ q, w (.inr q) = 0) {α} (c : Comp S.pk.Q S.pk.R α) :
    (liftPk c).Cost w 0 := Cost.subst (fun q => (hw (.inr q)) ▸ Cost.ask _) (Cost.zero c)

end Sylvanite.Suite.Poprf
