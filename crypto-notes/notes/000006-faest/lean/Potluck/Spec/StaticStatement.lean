import Potluck.Spec.StaticReduction
import Potluck.Spec.ThresholdStatement
import Potluck.Spec.SingleUse
/-!
# Unforgeability against static corruptions, in the standard model

The hash `H` and the PRF `F` are any fixed functions, for example both SHAKE. The propositions are proved in
`Potluck/Static/Main.lean`, `Potluck/Static/Votes.lean` and `Potluck/Callers.lean`. They need no hypothesis on the CRT tables.
-/
namespace Faest.Static

/-- Quantify over parameter sets, tables, `n < 2^λ`, signers with or without records, fewer than `t` corrupt parties,
safe codes and bounded forgers. -/
def ForAllSetups (P : (G : Group) → Setup G → Forger G → Budget → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n t f : Nat) (records : Bool), n < 2 ^ s.params.lam →
    let G : Group := ⟨faest s T skWithX, n, t, f, records⟩
    ∀ E : Setup G, E.corrupt.length < t → (∀ sid, (E.code sid).Safe) → ∀ A q, Bounded A q → P G E A q

/-- Existential and strong unforgeability. -/
def Unforgeable : Prop := ForAllSetups fun G E A q => ∀ (H : Query → G.C.Ans) (F : Prf G) (strong : Bool),
  probWith H (game E F strong A) ≤ probWith H (G.C.preGame strong (reduction E A))
    + probWith H (G.C.collisionGame (collisionFinder E A)) + advPrf H F (experiment E strong A)
    + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam

/-- The reduction hashes the message of each request, and computes the IV of each session. -/
def qReduction (q : Budget) (tag : Tag) : Nat :=
  q.hash tag + (if tag = .H20 then q.round1 + q.round2 else 0) + (if tag = .Hlbl ∨ tag = .H4 then q.presign else 0)

def PrfQ.isCoins {G : Group} : PrfQ G → Bool | .coins .. => true | _ => false
def PrfQ.isMask {G : Group} : PrfQ G → Bool | .mask .. => true | _ => false

def Resources : Prop := ForAllSetups fun G E A q =>
  G.C.PreBounded (reduction E A) (qReduction q) q.sign q.presign ∧
  (collisionFinder E A).AtMost (fun x : Query => x.tag = .H20) (qReduction q .H20 + q.sign + 1) ∧
  ∀ strong, (experiment E strong A).AtMost PrfQ.isCoins (G.n * q.presign) ∧
    (experiment E strong A).AtMost PrfQ.isMask (G.n * q.round1)

/-- The three rules of `SingleUse.lean` give single use in this game too, on every run. -/
def RulesGiveSingleUse : Prop := ∀ (G : Group) (E : Setup G) (A : Forger G), E.corrupt.length < G.t →
  (play E A).Always fun (_, _, s) => (∀ sid, G.Coordinated (·.req.mu) s sid) → G.singleUse s = true

/-- `game` without its test of single use. -/
def forges {G : Group} (E : Setup G) (F : Prf G) (strong : Bool) (A : Forger G) : Prog G.C.O Bool := do
  let (pk, (msg, σs), s) ← withPrf F (play E A)
  let oks ← Prog.mapList (G.C.verifyBits' pk msg) σs
  pure (G.wins true strong s msg σs oks)

open Classical in
/-- Some session follows none of the three rules, with the first read as "one message". -/
noncomputable def breaksRules {G : Group} (E : Setup G) (F : Prf G) (A : Forger G) : Prog G.C.O Bool := do
  let (_, _, s) ← withPrf F (play E A)
  pure (decide ¬ ∀ sid, G.Coordinated (·.msg) s sid)

/-- So `Unforgeable` bounds all forgeries, up to the probability that the caller breaks its rule. -/
def RulesSuffice : Prop := ∀ (G : Group) (E : Setup G), E.corrupt.length < G.t → ∀ H F strong A,
  probWith H (forges E F strong A) ≤ probWith H (game E F strong A) + probWith H (breaksRules E F A)

/-- The callers pass on the Round-1 requests that `ok` approves. -/
def callers {G : Group} (ok : G.Sid → G.Quorum → Bool) : (q : Call G) → Prog (Api G) ((Api G).R q)
  | .round1 sid i Q msg known => if ok sid Q then Prog.ask (S := Api G) (.round1 sid i Q msg known) else pure none
  | q => Prog.ask (S := Api G) q

/-- `cor:rules` of the paper. With records and callers under rule (b) or (c), every forgery is a win in `game`, and the
callers add no call. -/
def CallersSuffice : Prop := ∀ (G : Group) (E : Setup G) ok (A : Forger G),
  E.corrupt.length < G.t → G.records = true → G.Policy ok →
  let B : Forger G := fun pk shares => (A pk shares).lift (callers ok)
  (∀ H F strong, probWith H (forges E F strong B) ≤ probWith H (game E F strong B)) ∧ ∀ q, Bounded A q → Bounded B q

end Faest.Static
