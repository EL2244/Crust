import Selection.Spec.ThresholdSanity
import Selection.Spec.Owner
/-! # The parts together: callers on the box, and both parts of `thm:main` in the random-oracle model -/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind
variable (G : Protocol) (B : Box)

/-- `callers`, for the interface of the box. -/
def boxCallers (rule : Sid G → Duty G) (pk : G.S.PK) :
    (q : BoxCall G) → G.Records → Prog (G.BoxApi B) ((G.BoxApi B).R q × G.Records)
  | .round1 sid i Q msg known, records => do
    let Y ← (G.S.others (G.digest pk msg)).lift (S := G.S.All) fun q => ask (S := G.BoxApi B) (.fn q)
    if G.approves (rule sid).rule records sid i Q Y then
      .query (.round1 sid i Q msg known) fun r =>
        pure (r, if (rule sid).early || r.isSome then (sid, i, Y) :: records else records)
    else pure (none, records)
  | q, records => .query q fun r => pure (r, records)

/-- Keys and presignatures come from the box, callers follow the rules, and every forgery counts. -/
def deployed (rule : Sid G → Duty G) (f : Prf G) (A : G.BoxForger B) : Prog G.S.All Bool := do
  G.forged (← G.withPrf f (G.boxPlay B fun pk sh => do pure (← (A pk sh).simulate (G.boxCallers B rule pk) []).1))

def DeployedUnforgeable : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ rule F f (A : G.BoxForger B) (q q₂ : Nat),
  (∀ pk sh, (A pk sh).AtMost BoxCall.isCheck q ∧ (A pk sh).AtMost (BoxCall.leadsTo Call.isRound2) q₂) →
  G.S.probWith F (G.deployed B rule f A) ≤
    G.advantages F f (G.behind rule (G.ofBox B A)) + ((B.degree * q + q₂ : Nat) : Rat) / 2 ^ G.S.lam

/-- With `t` corrupt holders this game is won as often as the single signer signs. -/
def DeployedIsWon : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ B (victims : List G.Party), victims.Nodup →
  G.t ≤ victims.length → (∀ i ∈ victims, i ∈ G.corrupt) → ∀ rule F f msg,
  G.S.probWith F (G.deployed B rule f (Sanity.thief G B victims msg)) = G.S.probWith F (Sanity.correct G msg)

/-- The right side of both parts of `thm:main`, with random oracles for the last hash and the `g_j`. -/
def boundROM (o : G.S.Others) (f : Prf G) (sim : G.S.Simulator) (p : Rat) (A : G.Forger) (q : Budget) : Rat :=
  let qp := q.presign + q.sign
  G.S.probROM o (G.S.nmaGame (G.S.nmaForger sim (G.reduction A))) +
    G.S.advAsk o G.S.preBy sim qp (G.S.asker sim (G.reduction A)) +
    G.S.guessTerm (q.fn + (G.S.d + G.S.c) * qp) qp p +
    G.S.probROM o (G.crGame (G.collisionFinder A)) +
    (G.S.probROM o (G.withPrf f (G.experiment A)) - G.S.probROM o (G.withRandom (G.experiment A))) +
    (q.round2 : Rat) / 2 ^ G.S.lam

def UnforgeableROM : Prop := ForAll fun G => ∀ o f sim p, G.S.Unpredictable o sim p →
  ∀ (A : G.Forger) q, Bounded Scheme.Query.isHash A q → G.S.probROM o (G.game f A) ≤ G.boundROM o f sim p A q

/-- `q.fn` bounds the calls of the last hash and the `g_j`. -/
def BoxBounded {G : Protocol} {B : Box} (A : G.BoxForger B) (checks : Nat) (q : Budget) : Prop := ∀ pk sh,
  let atMost (p : Call G → Bool) := (A pk sh).AtMost (BoxCall.leadsTo p)
  (A pk sh).AtMost BoxCall.isCheck checks ∧ atMost (Call.isFn Scheme.Query.isHash) q.fn ∧ atMost Call.isSign q.sign ∧
    atMost Call.isPresign q.presign ∧ atMost Call.isRound1 q.round1 ∧ atMost Call.isRound2 q.round2

/-- The honest coordinator meets these budgets, and the calls of the last hash and the `g_j` have these costs. -/
def HonestBudgets : Prop := ∀ (G : Protocol) (p : Sanity.Plan G) msg default B first earlier,
  let A : G.Forger := fun pk => do pure (msg, ← Sanity.coordinator G p msg msg default pk)
  let q : Budget := ⟨G.S.d + G.S.c, 0, 1, (G.members p.Q).length, p.R.length⟩
  Bounded Scheme.Query.isHash A q ∧ BoxBounded (Sanity.onBox G B first earlier A) (earlier.length + 1) q ∧
    ∀ v, (∀ pk μ σ, (G.S.check pk μ σ).AtMost Scheme.Query.isHash v) →
      Costs.Hold ⟨0, 0, 0, 0, G.S.d + G.S.c, 0, v⟩ G Scheme.Query.isHash

def DeployedROM : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ rule o f sim p, G.S.Unpredictable o sim p →
  ∀ (A : G.BoxForger B) (checks : Nat) q, BoxBounded A checks q →
  G.S.probROM o (G.deployed B rule f A) ≤
    G.boundROM o f sim p (G.behind rule (G.ofBox B A)) q + ((B.degree * checks : Nat) : Rat) / 2 ^ G.S.lam

end Selection.Protocol
