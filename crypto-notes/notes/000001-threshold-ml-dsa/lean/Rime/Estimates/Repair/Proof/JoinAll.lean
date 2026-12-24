import Rime.Estimates.Repair.Proof.HashBytes.Top
import Rime.Estimates.Repair.Proof.JoinCd
import Rime.Estimates.Repair.Proof.JoinWit
namespace Rime.Estimates.Repair.Join
variable [Caps]
theorem proved : Whole.Claims ∧ Wide.Claims ∧ Wide.Witnessed ∧ Claims ∧ Runs ∧ Digested :=
  ⟨Whole.claims, Wide.claims, Wide.witnessed, claims, runs, digested⟩
end Rime.Estimates.Repair.Join
