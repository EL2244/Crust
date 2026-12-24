import Potluck.Spec.SingleUse
/-!
# The game without the single-use requirement

A forgery against a deployment is a win in `Group.game` unless the signers that are never corrupted break all
three rules of `SingleUse.lean` in some session. A forger can bring that about, unless the callers stop it.
The proofs are in `Potluck/Deployment.lean` and `Potluck/Callers.lean`.
-/
namespace Faest
open Prog hiding pure bind
namespace Group
variable (G : Group)

/-- `game` without the test of `singleUse`. -/
def forges (strong : Bool) (A : G.Forger) : Prog G.C.O Bool := do
  let (pk, (msg, σs), s) ← G.play A
  let oks ← mapList (G.C.verifyBits' pk msg) σs
  pure (G.wins true strong s msg σs oks)

def honestPart (s : State G) : State G := { s with votes := s.votes.filter (·.party ∉ s.corrupt) }

open Classical in
noncomputable def breaksRules (A : G.Forger) : Prog G.C.O Bool := do
  let (_, _, s) ← G.play A
  pure (decide ¬ ∀ sid, G.Coordinated (·.msg) (G.honestPart s) sid)

/-- The callers pass on the Round-1 requests that `ok` approves. -/
def callers (ok : Sid G → G.Quorum → Bool) : (q : Call G) → Prog G.Api (G.Api.R q)
  | .round1 sid i Q msg => if ok sid Q then ask (S := G.Api) (.round1 sid i Q msg) else pure none
  | q => ask (S := G.Api) q

end Group

/-- For every fixed hash function, and for a random oracle. -/
def RulesSuffice : Prop := ∀ (G : Group) (strong : Bool) (A : G.Forger), G.f < G.t →
  (∀ H, probWith H (G.forges strong A) ≤ probWith H (G.game strong A) + probWith H (G.breaksRules A)) ∧
  probROM (G.forges strong A) ≤ probROM (G.game strong A) + probROM (G.breaksRules A)

/-- `cor:rules` of the paper. With records and callers under rule (b) or (c), every forgery is a win in `game`, and the
callers add no call. -/
def CallersSuffice : Prop := ∀ (G : Group) ok (A : G.Forger), G.f < G.t → G.records = true → G.Policy ok →
  let B : G.Forger := fun pk => (A pk).lift (G.callers ok)
  (∀ strong, (∀ H, probWith H (G.forges strong B) ≤ probWith H (G.game strong B)) ∧
    probROM (G.forges strong B) ≤ probROM (G.game strong B)) ∧ ∀ q, G.Bounded A q → G.Bounded B q

end Faest
