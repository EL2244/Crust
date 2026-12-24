import Rime.Estimates.Repair.Proof.JoinSpec
import Rime.Estimates.Repair.Proof.Statement.Cd
open Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair
variable [Caps]
def Wide.digested : Wide.Route :=
  ⟨Bound.digested, fun _ _ _ _ => fun | .inr (.inr (.inr (.inl (.a rho)))) => some (rho, id) | _ => none⟩
def Join.Digested : Prop := Whole.Through digested ∧ Wide.Through Wide.digested ∧ Join.Through Wide.digested
end Rime.Estimates.Repair
