import Rep3.Spec.FromOrdinary
import Potluck.Spec.Counters
/-! # The search for a counter in the three-party deployments (proved in `Rep3/EndToEnd/Counters.lean`) -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

/-- Round 2 finds no counter, or an owner returns no signature. -/
def failed {C : Ctx} (owned : Bool) : (q : Call C) → (Api C).R q → Bool
  | .sign .., σ => owned && σ.isNone
  | .round2 .., r => r.isNoCounter
  | _, _ => false

/-- Under a hash that has counters no call fails, in any state. All games with a fixed hash answer calls by `parties`. -/
def NoCallFails : Prop := ∀ D : Scenario, D.C.HasCounters' D.H → ∀ owner q s,
  (D.parties owner q s).Always fun r => failed owner.isSome q r.1 = false

/-- Without an admissible counter, a signer that is ready fails unless it refuses the MAC. An owner fails when signing does. -/
def CallsFailWithoutCounter : Prop := ∀ (D : Scenario) s msg,
  (∀ owner ses i pk ch2 a m, D.ready owner s ses i = some (pk, ch2) →
    (¬ ∃ ctr, D.C.Admits D.H (D.C.z3' ch2 a.toList (withHash D.H (D.C.digest pk msg)) ctr)) →
    (D.parties owner (.round2 ses i msg a m) s).Always fun r => r.1 = .badMac ∨ failed owner.isSome (.round2 ses i msg a m) r.1) ∧
  ∀ o rho, (D.parties (some o) (.sign msg rho) s).Always fun r =>
    failed true (.sign msg rho) r.1 = (withHash D.H (D.C.sign' o.k o.pk msg rho)).isNone

/-- As `advantage`, for the event that some call fails. -/
def Scenario.fails (D : Scenario) (A : Adversary D.C) : Rat := Prog.prob do
  let play : Prog (Needs D.C) Bool := do
    let owner ← D.drawOwner
    pure (← ((A (D.told owner)).noticing (failed D.dealt)).simulate (D.parties owner) {}).1
  pure (← (play.simulate (keys D.C) []).simulate (realBoxes D) fun _ => {}).1.1

def oracleFailed {C : Ctx} (owned : Bool) : (q : (AndHash (Api C) C.P.M).Q) → (AndHash (Api C) C.P.M).R q → Bool
  | .inl q, r => failed owned q r
  | .inr _, _ => false

/-- As `oracleAdvantage`, for the event that some call fails. -/
def Scenario.oracleFails (D : Scenario) (A : OracleAdversary D.C) : Rat := Prog.prob do
  let play : Prog (AndHash (Needs D.C) D.C.P.M) Bool := do
    let owner ← D.drawOwner
    pure (← ((A (D.told owner)).noticing (oracleFailed D.dealt)).simulate (D.oracleParties owner) {}).1
  pure (← ((play.simulate (sampling D.H) []).simulate (keys D.C) []).simulate (realBoxes D) fun _ => {}).1.1.1

/-- With the four random oracles of `FromOrdinary`, for any number of calls. -/
def OracleCallFails : Prop := ∀ (D : Scenario) s T sk, D.C = faest s T sk → ∀ A, D.oracleFails A ≤ 1 / 2 ^ 2600

/-- The event with oracles is the mean of that for a fixed hash. -/
def OracleFailsAverages : Prop := ∀ (D : Scenario) (A : OracleAdversary D.C),
  Averages D.H (fun H => Scenario.fails { D with H } fun start => fixing H (A start)) (D.oracleFails A)

/-- One call to the owner fails with probability `epsNone`. -/
def OneOracleCallFails : Prop := ∀ (D : Scenario) msg rho out, D.dealt = true →
  D.oracleFails (fun _ => .query (.inl (.sign msg rho)) fun _ => pure out) = D.C.epsNone

end Faest.Rep3.E2E
