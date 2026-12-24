import Shamir.Spec.RealGame
import Potluck.Spec.Counters
/-! # The search for a counter in the deployments for `t` of `n` (proved in `Shamir/EndToEnd/Counters.lean`) -/
namespace Faest.Shamir.E2E
open Rep3 (withHash)

/-- Round 2 finds no counter, or an owner returns no signature. -/
def failed {G : Group} (owned : Bool) : (q : Call G) → (Api G).R q → Bool
  | .sign .., σ => owned && σ.isNone
  | .round2 .., r => r.isNoCounter
  | _, _ => false

/-- Under a hash that has counters no call fails, in any state. All games answer calls by `parties`. -/
def NoCallFails : Prop := ∀ D : Scenario, D.C.HasCounters' D.H → ∀ owner q s,
  (D.parties owner q s).Always fun r => failed owner.isSome q r.1 = false

/-- Without an admissible counter, a signer that is ready fails unless it refuses the MAC. An owner fails when signing does. -/
def CallsFailWithoutCounter : Prop := ∀ (D : Scenario) s msg,
  (∀ owner ses i pk ch2 a m, D.ready owner s ses i = some (pk, ch2) →
    (¬ ∃ ctr, D.C.Admits D.H (D.C.z3' ch2 a.toList (withHash D.H (D.C.digest pk msg)) ctr)) →
    (D.parties owner (.round2 ses i msg a m) s).Always fun r => r.1 = .badMac ∨ failed owner.isSome (.round2 ses i msg a m) r.1) ∧
  ∀ o rho, (D.parties (some o) (.sign msg rho) s).Always fun r =>
    failed true (.sign msg rho) r.1 = (withHash D.H (D.C.sign' o.k o.pk msg rho)).isNone

end Faest.Shamir.E2E
