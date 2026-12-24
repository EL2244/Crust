import Potluck.Spec.Deployment
import Potluck.Spec.QuantumStatic
import Potluck.Spec.Sanity
/-!
# `CallersSuffice` and `RulesSuffice` are not vacuous

The paper's rules are policies, callers pass on what they approve, and the games without the test of single use count forgeries that
the other games do not. The proofs are in `Potluck/CallersChecks.lean`.
-/
namespace Faest.Rules
open Checks (AllSets)

/-- The two rules of `cor:rules`: the quorum that a function assigns to `sid`, or every quorum that is large enough. -/
def PaperPolicies : Prop := ∀ G : Group, (∀ assign : G.Sid → G.Quorum, G.Policy fun sid Q => Q == assign sid) ∧
  G.Policy fun sid Q => decide (sid.signers.length + G.t ≤ 2 * (G.members Q).length)

/-- Callers pass on every call but a Round-1 request that `ok` does not approve. -/
def CallersPassOn : Prop := ∀ (G : Group) ok,
  (∀ q, (∀ sid i Q msg, q = .round1 sid i Q msg → ok sid Q) → G.callers ok q = Prog.ask (S := G.Api) q) ∧
  ∀ q, (∀ sid i Q msg known, q = .round1 sid i Q msg known → ok sid Q) → Static.callers ok q = Prog.ask (S := Static.Api G) q

/-- The first program outputs `true` almost always, and the second almost never. -/
def Apart (C : Ctx) (p q : Prog C.O Bool) : Prop := 1 - (1 / 2) ^ 4096 ≤ probROM p ∧ probROM q ≤ 1 / 2 ^ (2 * C.P.lam)

/-- At 2-of-3 with one corruption, `CallersSuffice` fails without records under rule (b), and with records if the callers approve two
quorums of two. The forger completes requests for two messages in one session, and signs a third with a key found by search. -/
def RulesNeeded : Prop := AllSets fun C => ∀ strong records,
  let G : Group := ⟨C, 3, 2, 1, records⟩
  let ok (_ : G.Sid) (Q : G.Quorum) := Q == #v[true, true, false] || records && Q == #v[true, false, true]
  (∃ A : G.Forger, let B : G.Forger := fun pk => (A pk).lift (G.callers ok)
    Apart C (G.forges strong B) (G.game strong B)) ∧
  ∀ (E : Static.Setup G) F, E.corrupt = [0] →
    ∃ A : Static.Forger G, let B : Static.Forger G := fun pk shares => (A pk shares).lift (Static.callers ok)
      Apart C (Static.forges E F strong B) (Static.game E F strong B)

/-- On classical forgers, `quantumForges` is `forges`. -/
def QForgesExtends : Prop := ∀ (G : Group) (E : Static.Setup G) F strong (A : Static.Forger G),
  Static.quantumForges E F strong ⟨1, fun pk shares => .ofProg (A pk shares)⟩ = .ofProg (Static.forges E F strong A)

end Faest.Rules
