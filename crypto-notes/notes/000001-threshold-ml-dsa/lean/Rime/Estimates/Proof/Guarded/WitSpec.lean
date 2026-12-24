import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Estimates.Strict.Wit
open Classical Finset Function Shared.Games Common
def free : Room := ⟨true, true, fun _ => true⟩
def Parts {α β γ : Type} (sure : Prop) (lax : PMF (Option α × β)) (strict : PMF (Option α × γ)) (s : γ) : Prop :=
  (∀ r ∈ lax.support, r.1.isSome) ∧ if sure then ∀ r ∈ strict.support, r = (none, s) else (none, s) ∈ strict.support
open Rime.Estimates.Masked
variable {ρ : Row} {W : World ρ.n}
def Full : (x : Req ρ W) → x.Rep → Prop | .answer .., z => ∃ m, (z m).isSome | _, _ => True
inductive Test | draw | last | zero | twin | sd | bare
end Rime.Estimates.Strict.Wit
