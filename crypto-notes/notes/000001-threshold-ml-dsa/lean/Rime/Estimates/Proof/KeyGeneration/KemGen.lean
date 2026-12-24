import Common.Hops.Proof.LawVia
import Common.Tools.Prog
noncomputable section
namespace Rime.Estimates.Keygen.Kem
open Classical Function Common
open scoped ENNReal
variable {I Q α β γ Z Z' σ τ : Type} {V : Z → Type} {V' : Z' → Type}

theorem via_via {Z'' : Type} {V'' : Z'' → Type} (r : (z : Z) → Prog Z' V' (V z)) (r' : (z : Z') → Prog Z'' V'' (V' z)) (p : Prog Z V α) :
    (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind r' (r z) _).trans (congrArg _ (funext ih))

end Rime.Estimates.Keygen.Kem
